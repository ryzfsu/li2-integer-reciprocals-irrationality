/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082F03U : Rat := ((29609408868940997524101 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082F03LogArgument : Rat := ((877323010114801432595172362595700212075858201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082F03AtanArgument : Rat := ((9869802956313665841367 : Rat) / 259468804950000000000)
theorem q11EdgeS002G008082F03U_exact : q11EdgeS002G008082X + frequencyEdge 3 = q11EdgeS002G008082F03U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 2 + (7 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (29609408868940997524101 : Int) * 5023108504669233245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G008082X + frequencyEdge 3) = N3.frac (29609408868940997524101) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082F03U = N3.frac (29609408868940997524101) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29609408868940997524101 : Int) * 5023108504669233245000 = (29609408868940997524101 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X + frequencyEdge 3) = q11EdgeS002G008082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082F03LogArgument_exact : q11EdgeS002G008082F03U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082F03LogArgument := by
  have hBridge1 : q11EdgeS002G008082F03U = N3.frac (29609408868940997524101) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29609408868940997524101 : Int) * (29609408868940997524101 : Int) * (25231619049680380424685904096213230025000000 : Int) = (876717093568121802294649862595700212075858201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082F03U * q11EdgeS002G008082F03U) = N3.frac (876717093568121802294649862595700212075858201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03U ^ 2) = (q11EdgeS002G008082F03U * q11EdgeS002G008082F03U) := pow_two q11EdgeS002G008082F03U
  have hBridge8 : (q11EdgeS002G008082F03U ^ 2) = N3.frac (876717093568121802294649862595700212075858201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((876717093568121802294649862595700212075858201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (877323010114801432595172362595700212075858201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082F03U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (877323010114801432595172362595700212075858201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082F03LogArgument = N3.frac (877323010114801432595172362595700212075858201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (877323010114801432595172362595700212075858201 : Int) * 25231619049680380424685904096213230025000000 = (877323010114801432595172362595700212075858201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082F03U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082F03AtanArgument_exact : q11EdgeS002G008082F03U / q11EdgeS002G008082Y = q11EdgeS002G008082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G008082F03U = N3.frac (29609408868940997524101) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29609408868940997524101 : Int) * 1004621700933846649 * (259468804950000000000 : Int) = (9869802956313665841367 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082F03U / q11EdgeS002G008082Y) = N3.frac (9869802956313665841367) (259468804950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082F03AtanArgument = N3.frac (9869802956313665841367) (259468804950000000000) := rfl
  have hInt10 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9869802956313665841367 : Int) * 259468804950000000000 = (9869802956313665841367 : Int) * 259468804950000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082F03U / q11EdgeS002G008082Y) = q11EdgeS002G008082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082F03LogK : Int := 5
def q11EdgeS002G008082F03LogDown : Rat := ((37334837977 : Rat) / 34359738368)
def q11EdgeS002G008082F03LogUp : Rat := ((1194714815265 : Rat) / 1099511627776)
def q11EdgeS002G008082F03LogY : Rat := ((2975099609 : Rat) / 71694576345)
theorem q11EdgeS002G008082F03LogK_exact : logRed q11EdgeS002G008082F03LogArgument = q11EdgeS002G008082F03LogK := by
  have hBridge1 : q11EdgeS002G008082F03LogArgument = N3.frac (877323010114801432595172362595700212075858201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1065860378057647569325651297527174638381801 : Int) * 877323010114801432595172362595700212075858201 + (-37060793974355798329885645218315116646172439 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082F03LogArgument.num = (877323010114801432595172362595700212075858201 : Int) ∧ q11EdgeS002G008082F03LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (1065860378057647569325651297527174638381801) (-37060793974355798329885645218315116646172439) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 877323010114801432595172362595700212075858201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (877323010114801432595172362595700212075858201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 877323010114801432595172362595700212075858201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (807411809589772173589948931078823360800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (877323010114801432595172362595700212075858201 : Int) * 1 * (807411809589772173589948931078823360800000000 : Int) = (877323010114801432595172362595700212075858201 : Int) * 25231619049680380424685904096213230025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082F03LogArgument / pow2z (5 : Int)) = N3.frac (877323010114801432595172362595700212075858201) (807411809589772173589948931078823360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (807411809589772173589948931078823360800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 807411809589772173589948931078823360799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (877323010114801432595172362595700212075858201 : Int) * 3 ≤ (4 : Int) * 807411809589772173589948931078823360800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597678208014684396574278636528192806972425397 rfl
  have hBridge42 : (q11EdgeS002G008082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (807411809589772173589948931078823360800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 807411809589772173589948931078823360799999999 rfl
  have hInt45 : (2 : Int) * 807411809589772173589948931078823360800000000 ≤ (877323010114801432595172362595700212075858201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017145411164859950605619225629453914627574603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G008082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 877323010114801432595172362595700212075858201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G008082F03LogDown_exact : rdn (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK) = q11EdgeS002G008082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogArgument = N3.frac (877323010114801432595172362595700212075858201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (807411809589772173589948931078823360800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (877323010114801432595172362595700212075858201 : Int) * 1 * (807411809589772173589948931078823360800000000 : Int) = (877323010114801432595172362595700212075858201 : Int) * 25231619049680380424685904096213230025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK) = N3.frac (877323010114801432595172362595700212075858201) (807411809589772173589948931078823360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (807411809589772173589948931078823360800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194714815264 : Int) * 807411809589772173589948931078823360800000000 ≤ (877323010114801432595172362595700212075858201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648829789371131555855317037375643322468990976 rfl
  have hInt18 : (877323010114801432595172362595700212075858201 : Int) * 1099511627776 < ((1194714815264 : Int)+1) * 807411809589772173589948931078823360800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158582020218640617734631893703180038331009023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK)) = N3.frac (1194714815264) 1099511627776 := root129_rdn_cert (1194714815264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F03LogDown = N3.frac (37334837977) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194714815264 : Int) * 34359738368 = (37334837977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK)) = q11EdgeS002G008082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F03LogUp_exact : rup (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK) = q11EdgeS002G008082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogArgument = N3.frac (877323010114801432595172362595700212075858201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (807411809589772173589948931078823360800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (877323010114801432595172362595700212075858201 : Int) * 1 * (807411809589772173589948931078823360800000000 : Int) = (877323010114801432595172362595700212075858201 : Int) * 25231619049680380424685904096213230025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK) = N3.frac (877323010114801432595172362595700212075858201) (807411809589772173589948931078823360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (807411809589772173589948931078823360800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194714815265 : Int)-1) * 807411809589772173589948931078823360800000000 < (877323010114801432595172362595700212075858201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648829789371131555855317037375643322468990975 rfl
  have hInt18 : (877323010114801432595172362595700212075858201 : Int) * 1099511627776 ≤ (1194714815265 : Int) * 807411809589772173589948931078823360800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158582020218640617734631893703180038331009024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK)) = N3.frac (1194714815265) 1099511627776 := root129_rup_cert (1194714815265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F03LogUp = N3.frac (1194714815265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194714815265 : Int) * 1099511627776 = (1194714815265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082F03LogArgument / pow2z q11EdgeS002G008082F03LogK)) = q11EdgeS002G008082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F03LogY_exact : logCoordinate q11EdgeS002G008082F03LogDown = q11EdgeS002G008082F03LogY := by
  have hBridge1 : q11EdgeS002G008082F03LogDown = N3.frac (37334837977) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((37334837977 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (2975099609 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082F03LogDown - (1 : Rat)) = N3.frac (2975099609) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((37334837977 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (71694576345 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082F03LogDown + (1 : Rat)) = N3.frac (71694576345) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2975099609 : Int) * 34359738368 * (71694576345 : Int) = (2975099609 : Int) * 34359738368 * (71694576345 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082F03LogDown - (1 : Rat)) / (q11EdgeS002G008082F03LogDown + (1 : Rat))) = N3.frac (2975099609) (71694576345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082F03LogDown = ((q11EdgeS002G008082F03LogDown - (1 : Rat)) / (q11EdgeS002G008082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082F03LogDown = N3.frac (2975099609) (71694576345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt23 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2975099609 : Int) * 71694576345 = (2975099609 : Int) * 71694576345 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082F03LogDown = q11EdgeS002G008082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082F03LogH0 : Rat := ((4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764 : Rat) / 4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875)
def q11EdgeS002G008082F03LogH1 : Rat := ((284687483747834277193338264263898274958619021350135163896689792407829080746123491893169 : Rat) / 853179865657088008314481840366412859703799923242634989571086388086463201351757007421875)
def q11EdgeS002G008082F03LogH2 : Rat := ((33237821731688289498507875665420902844782260536827949873573851424 : Rat) / 165984674970381559812022102580953641961246064417055623481442171875)
def q11EdgeS002G008082F03LogH3 : Rat := ((4619334771115856619241565783773129187703529 : Rat) / 32292032939390222312725098964335471083161875)
def q11EdgeS002G008082F03LogH4 : Rat := ((699023407522600206484 : Rat) / 6282359450019929905475)
def q11EdgeS002G008082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F03LogP1 : Rat := ((8851217683471952881 : Rat) / 5140112277289033559025)
def q11EdgeS002G008082F03LogP2 : Rat := ((78344054480206603860922728967884200161 : Rat) / 26420754223137454619502353698092658158950625)
def q11EdgeS002G008082F03LogP3 : Rat := ((693440280410094767808329795504541176816129751703364613841 : Rat) / 135805643157584912573472629384416616150110416341227328302998140625)
def q11EdgeS002G008082F03LogP4 : Rat := ((6137790872397580438671859927815736073823066354880723084212143337298712425921 : Rat) / 698056253719435643166394233027065067030381755380337718739979772070742619287801187890625)
def q11EdgeS002G008082F03LogP5 : Rat := ((54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401 : Rat) / 3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625)
def q11EdgeS002G008082F03LogP6 : Rat := ((480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281 : Rat) / 18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625)
theorem q11EdgeS002G008082F03LogH6_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 6 0 = q11EdgeS002G008082F03LogH6 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082F03LogH5_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 5 1 = q11EdgeS002G008082F03LogH5 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8851217683471952881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5140112277289033559025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH6)) = q11EdgeS002G008082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 5 0 q11EdgeS002G008082F03LogH6 q11EdgeS002G008082F03LogH5 q11EdgeS002G008082F03LogH6_exact hBridge32
theorem q11EdgeS002G008082F03LogH4_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 4 2 = q11EdgeS002G008082F03LogH4 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH4 = N3.frac (699023407522600206484) (6282359450019929905475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56541235050179369149275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8851217683471952881 : Int) * (1 : Int) * (56541235050179369149275 : Int) = (8851217683471952881 : Int) * 5140112277289033559025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH5) = N3.frac (8851217683471952881) (56541235050179369149275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56541235050179369149275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6282359450019929905475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56541235050179369149275 + (8851217683471952881 : Int) * 9) * (6282359450019929905475 : Int) = (699023407522600206484 : Int) * 9 * 56541235050179369149275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH5)) = N3.frac (699023407522600206484) (6282359450019929905475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6282359450019929905475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6282359450019929905475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (699023407522600206484 : Int) * 6282359450019929905475 = (699023407522600206484 : Int) * 6282359450019929905475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH5)) = q11EdgeS002G008082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 4 1 q11EdgeS002G008082F03LogH5 q11EdgeS002G008082F03LogH4 q11EdgeS002G008082F03LogH5_exact hBridge32
theorem q11EdgeS002G008082F03LogH3_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 3 3 = q11EdgeS002G008082F03LogH3 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH3 = N3.frac (4619334771115856619241565783773129187703529) (32292032939390222312725098964335471083161875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F03LogH4 = N3.frac (699023407522600206484) (6282359450019929905475) := rfl
  have hInt19 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6282359450019929905475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32292032939390222312725098964335471083161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8851217683471952881 : Int) * (699023407522600206484 : Int) * (32292032939390222312725098964335471083161875 : Int) = (6187208345824860280837360296633318680404 : Int) * 5140112277289033559025 * 6282359450019929905475 := rfl
  have hBridge23 : ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH4) = N3.frac (6187208345824860280837360296633318680404) (32292032939390222312725098964335471083161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32292032939390222312725098964335471083161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32292032939390222312725098964335471083161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32292032939390222312725098964335471083161875 + (6187208345824860280837360296633318680404 : Int) * 7) * (32292032939390222312725098964335471083161875 : Int) = (4619334771115856619241565783773129187703529 : Int) * 7 * 32292032939390222312725098964335471083161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH4)) = N3.frac (4619334771115856619241565783773129187703529) (32292032939390222312725098964335471083161875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32292032939390222312725098964335471083161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32292032939390222312725098964335471083161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4619334771115856619241565783773129187703529 : Int) * 32292032939390222312725098964335471083161875 = (4619334771115856619241565783773129187703529 : Int) * 32292032939390222312725098964335471083161875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH4)) = q11EdgeS002G008082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 3 2 q11EdgeS002G008082F03LogH4 q11EdgeS002G008082F03LogH3 q11EdgeS002G008082F03LogH4_exact hBridge32
theorem q11EdgeS002G008082F03LogH2_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 2 4 = q11EdgeS002G008082F03LogH2 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH2 = N3.frac (33237821731688289498507875665420902844782260536827949873573851424) (165984674970381559812022102580953641961246064417055623481442171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F03LogH3 = N3.frac (4619334771115856619241565783773129187703529) (32292032939390222312725098964335471083161875) := rfl
  have hInt19 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32292032939390222312725098964335471083161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165984674970381559812022102580953641961246064417055623481442171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8851217683471952881 : Int) * (4619334771115856619241565783773129187703529 : Int) * (165984674970381559812022102580953641961246064417055623481442171875 : Int) = (40886737611977536103455149230174452533047653416825177285417049 : Int) * 5140112277289033559025 * 32292032939390222312725098964335471083161875 := rfl
  have hBridge23 : ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH3) = N3.frac (40886737611977536103455149230174452533047653416825177285417049) (165984674970381559812022102580953641961246064417055623481442171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165984674970381559812022102580953641961246064417055623481442171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165984674970381559812022102580953641961246064417055623481442171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165984674970381559812022102580953641961246064417055623481442171875 + (40886737611977536103455149230174452533047653416825177285417049 : Int) * 5) * (165984674970381559812022102580953641961246064417055623481442171875 : Int) = (33237821731688289498507875665420902844782260536827949873573851424 : Int) * 5 * 165984674970381559812022102580953641961246064417055623481442171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH3)) = N3.frac (33237821731688289498507875665420902844782260536827949873573851424) (165984674970381559812022102580953641961246064417055623481442171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165984674970381559812022102580953641961246064417055623481442171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165984674970381559812022102580953641961246064417055623481442171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33237821731688289498507875665420902844782260536827949873573851424 : Int) * 165984674970381559812022102580953641961246064417055623481442171875 = (33237821731688289498507875665420902844782260536827949873573851424 : Int) * 165984674970381559812022102580953641961246064417055623481442171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH3)) = q11EdgeS002G008082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 2 3 q11EdgeS002G008082F03LogH3 q11EdgeS002G008082F03LogH2 q11EdgeS002G008082F03LogH3_exact hBridge32
theorem q11EdgeS002G008082F03LogH1_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 1 5 = q11EdgeS002G008082F03LogH1 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH1 = N3.frac (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169) (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F03LogH2 = N3.frac (33237821731688289498507875665420902844782260536827949873573851424) (165984674970381559812022102580953641961246064417055623481442171875) := rfl
  have hInt19 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165984674970381559812022102580953641961246064417055623481442171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8851217683471952881 : Int) * (33237821731688289498507875665420902844782260536827949873573851424 : Int) * (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) = (294195195471607755177650808427321724019046935923500706327663045674680295537822752544 : Int) * 5140112277289033559025 * 165984674970381559812022102580953641961246064417055623481442171875 := rfl
  have hBridge23 : ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH2) = N3.frac (294195195471607755177650808427321724019046935923500706327663045674680295537822752544) (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 + (294195195471607755177650808427321724019046935923500706327663045674680295537822752544 : Int) * 3) * (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) = (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169 : Int) * 3 * 853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH2)) = N3.frac (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169) (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169 : Int) * 853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 = (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169 : Int) * 853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH2)) = q11EdgeS002G008082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 1 4 q11EdgeS002G008082F03LogH2 q11EdgeS002G008082F03LogH1 q11EdgeS002G008082F03LogH2_exact hBridge32
theorem q11EdgeS002G008082F03LogH0_exact : hsum (q11EdgeS002G008082F03LogY ^ 2) 0 6 = q11EdgeS002G008082F03LogH0 := by
  have hBridge1 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt2 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge6 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge8 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F03LogH0 = N3.frac (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764) (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F03LogH1 = N3.frac (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169) (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875) := rfl
  have hInt19 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8851217683471952881 : Int) * (284687483747834277193338264263898274958619021350135163896689792407829080746123491893169 : Int) * (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) = (2519830890411964945386630319085091977653810910192121300030080676066225841031889946760239211288188253769889 : Int) * 5140112277289033559025 * 853179865657088008314481840366412859703799923242634989571086388086463201351757007421875 := rfl
  have hBridge23 : ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH1) = N3.frac (2519830890411964945386630319085091977653810910192121300030080676066225841031889946760239211288188253769889) (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 + (2519830890411964945386630319085091977653810910192121300030080676066225841031889946760239211288188253769889 : Int) * 1) * (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) = (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764 : Int) * 1 * 4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH1)) = N3.frac (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764) (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764 : Int) * 4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 = (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764 : Int) * 4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F03LogY ^ 2) * q11EdgeS002G008082F03LogH1)) = q11EdgeS002G008082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 0 5 q11EdgeS002G008082F03LogH1 q11EdgeS002G008082F03LogH0 q11EdgeS002G008082F03LogH1_exact hBridge32
theorem q11EdgeS002G008082F03LogP0_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F03LogP0 := by
  have hBridge1 : q11EdgeS002G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082F03LogP1_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F03LogP1 := by
  have hBridge1 : q11EdgeS002G008082F03LogP1 = N3.frac (8851217683471952881) (5140112277289033559025) := rfl
  have hBridge2 : q11EdgeS002G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt4 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge8 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge10 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8851217683471952881 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 1 * 5140112277289033559025 := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogP0 * (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8851217683471952881 : Int) * 5140112277289033559025 = (8851217683471952881 : Int) * 5140112277289033559025 := rfl
  have hBridge19 : (q11EdgeS002G008082F03LogP0 * (q11EdgeS002G008082F03LogY ^ 2)) = q11EdgeS002G008082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 0 q11EdgeS002G008082F03LogP0 q11EdgeS002G008082F03LogP1 q11EdgeS002G008082F03LogP0_exact hBridge19
theorem q11EdgeS002G008082F03LogP2_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F03LogP2 := by
  have hBridge1 : q11EdgeS002G008082F03LogP2 = N3.frac (78344054480206603860922728967884200161) (26420754223137454619502353698092658158950625) := rfl
  have hBridge2 : q11EdgeS002G008082F03LogP1 = N3.frac (8851217683471952881) (5140112277289033559025) := rfl
  have hBridge3 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt4 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge8 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge10 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge9.trans hBridge8
  have hInt11 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26420754223137454619502353698092658158950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8851217683471952881 : Int) * (8851217683471952881 : Int) * (26420754223137454619502353698092658158950625 : Int) = (78344054480206603860922728967884200161 : Int) * 5140112277289033559025 * 5140112277289033559025 := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogP1 * (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (78344054480206603860922728967884200161) (26420754223137454619502353698092658158950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26420754223137454619502353698092658158950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26420754223137454619502353698092658158950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78344054480206603860922728967884200161 : Int) * 26420754223137454619502353698092658158950625 = (78344054480206603860922728967884200161 : Int) * 26420754223137454619502353698092658158950625 := rfl
  have hBridge19 : (q11EdgeS002G008082F03LogP1 * (q11EdgeS002G008082F03LogY ^ 2)) = q11EdgeS002G008082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 1 q11EdgeS002G008082F03LogP1 q11EdgeS002G008082F03LogP2 q11EdgeS002G008082F03LogP1_exact hBridge19
theorem q11EdgeS002G008082F03LogP3_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F03LogP3 := by
  have hBridge1 : q11EdgeS002G008082F03LogP3 = N3.frac (693440280410094767808329795504541176816129751703364613841) (135805643157584912573472629384416616150110416341227328302998140625) := rfl
  have hBridge2 : q11EdgeS002G008082F03LogP2 = N3.frac (78344054480206603860922728967884200161) (26420754223137454619502353698092658158950625) := rfl
  have hBridge3 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt4 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge8 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge10 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge9.trans hBridge8
  have hInt11 : (26420754223137454619502353698092658158950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135805643157584912573472629384416616150110416341227328302998140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78344054480206603860922728967884200161 : Int) * (8851217683471952881 : Int) * (135805643157584912573472629384416616150110416341227328302998140625 : Int) = (693440280410094767808329795504541176816129751703364613841 : Int) * 26420754223137454619502353698092658158950625 * 5140112277289033559025 := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogP2 * (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (693440280410094767808329795504541176816129751703364613841) (135805643157584912573472629384416616150110416341227328302998140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135805643157584912573472629384416616150110416341227328302998140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135805643157584912573472629384416616150110416341227328302998140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (693440280410094767808329795504541176816129751703364613841 : Int) * 135805643157584912573472629384416616150110416341227328302998140625 = (693440280410094767808329795504541176816129751703364613841 : Int) * 135805643157584912573472629384416616150110416341227328302998140625 := rfl
  have hBridge19 : (q11EdgeS002G008082F03LogP2 * (q11EdgeS002G008082F03LogY ^ 2)) = q11EdgeS002G008082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 2 q11EdgeS002G008082F03LogP2 q11EdgeS002G008082F03LogP3 q11EdgeS002G008082F03LogP2_exact hBridge19
theorem q11EdgeS002G008082F03LogP4_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F03LogP4 := by
  have hBridge1 : q11EdgeS002G008082F03LogP4 = N3.frac (6137790872397580438671859927815736073823066354880723084212143337298712425921) (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625) := rfl
  have hBridge2 : q11EdgeS002G008082F03LogP3 = N3.frac (693440280410094767808329795504541176816129751703364613841) (135805643157584912573472629384416616150110416341227328302998140625) := rfl
  have hBridge3 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt4 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge8 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge10 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge9.trans hBridge8
  have hInt11 : (135805643157584912573472629384416616150110416341227328302998140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (693440280410094767808329795504541176816129751703364613841 : Int) * (8851217683471952881 : Int) * (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 : Int) = (6137790872397580438671859927815736073823066354880723084212143337298712425921 : Int) * 135805643157584912573472629384416616150110416341227328302998140625 * 5140112277289033559025 := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogP3 * (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (6137790872397580438671859927815736073823066354880723084212143337298712425921) (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6137790872397580438671859927815736073823066354880723084212143337298712425921 : Int) * 698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 = (6137790872397580438671859927815736073823066354880723084212143337298712425921 : Int) * 698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F03LogP3 * (q11EdgeS002G008082F03LogY ^ 2)) = q11EdgeS002G008082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 3 q11EdgeS002G008082F03LogP3 q11EdgeS002G008082F03LogP4 q11EdgeS002G008082F03LogP3_exact hBridge19
theorem q11EdgeS002G008082F03LogP5_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F03LogP5 := by
  have hBridge1 : q11EdgeS002G008082F03LogP5 = N3.frac (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401) (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625) := rfl
  have hBridge2 : q11EdgeS002G008082F03LogP4 = N3.frac (6137790872397580438671859927815736073823066354880723084212143337298712425921) (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625) := rfl
  have hBridge3 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt4 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge8 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge10 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge9.trans hBridge8
  have hInt11 : (698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6137790872397580438671859927815736073823066354880723084212143337298712425921 : Int) * (8851217683471952881 : Int) * (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 : Int) = (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401 : Int) * 698056253719435643166394233027065067030381755380337718739979772070742619287801187890625 * 5140112277289033559025 := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogP4 * (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401) (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401 : Int) * 3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 = (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401 : Int) * 3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 := rfl
  have hBridge19 : (q11EdgeS002G008082F03LogP4 * (q11EdgeS002G008082F03LogY ^ 2)) = q11EdgeS002G008082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 4 q11EdgeS002G008082F03LogP4 q11EdgeS002G008082F03LogP5 q11EdgeS002G008082F03LogP4_exact hBridge19
theorem q11EdgeS002G008082F03LogP6_exact : (q11EdgeS002G008082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F03LogP6 := by
  have hBridge1 : q11EdgeS002G008082F03LogP6 = N3.frac (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281) (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625) := rfl
  have hBridge2 : q11EdgeS002G008082F03LogP5 = N3.frac (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401) (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625) := rfl
  have hBridge3 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hInt4 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge8 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge10 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge9.trans hBridge8
  have hInt11 : (3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54326923107218208670390805093042174808844807010779034369244946901386123540666864848046915028401 : Int) * (8851217683471952881 : Int) * (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 : Int) = (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281 : Int) * 3588087519981659746363161028763238869768741008301326139063548950506351641986478915539289083805775076181640625 * 5140112277289033559025 := rfl
  have hBridge15 : (q11EdgeS002G008082F03LogP5 * (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281) (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281 : Int) * 18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 = (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281 : Int) * 18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 := rfl
  have hBridge19 : (q11EdgeS002G008082F03LogP5 * (q11EdgeS002G008082F03LogY ^ 2)) = q11EdgeS002G008082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03LogY ^ 2) 5 q11EdgeS002G008082F03LogP5 q11EdgeS002G008082F03LogP6 q11EdgeS002G008082F03LogP5_exact hBridge19
def q11EdgeS002G008082F03LogPositive : QI := ⟨((3901921911145 : Rat) / 1099511627776), ((3901921911147 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082F03LogPositive_exact : logPos q11EdgeS002G008082F03LogArgument q11EdgeS002G008082F03LogK = q11EdgeS002G008082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082F03LogArgument q11EdgeS002G008082F03LogK q11EdgeS002G008082F03LogDown q11EdgeS002G008082F03LogUp q11EdgeS002G008082F03LogY q11EdgeS002G008082F03LogH0 q11EdgeS002G008082F03LogP6 q11EdgeS002G008082F03LogPositive
    q11EdgeS002G008082F03LogDown_exact q11EdgeS002G008082F03LogUp_exact q11EdgeS002G008082F03LogY_exact q11EdgeS002G008082F03LogH0_exact q11EdgeS002G008082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03LogDown = N3.frac (37334837977) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G008082F03LogUp = N3.frac (1194714815265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082F03LogY = N3.frac (2975099609) (71694576345) := rfl
  have hBridge7 : q11EdgeS002G008082F03LogH0 = N3.frac (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764) (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875) := rfl
  have hBridge8 : q11EdgeS002G008082F03LogP6 = N3.frac (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281) (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (37334837977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37334837976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (71694576345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71694576344 rfl
  have hInt15 : (0 : Int) * 71694576345 ≤ (2975099609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2975099609 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G008082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2975099609 : Int) * (4387960133090218321611472332140821488361670598834035180155478797961607121602283897828113563862791059142441764 : Int) * (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) = (13054618476264296490350927585266476142963604249177933920372809531023367344490570277935416613055786209703374367381670276 : Int) * 71694576345 * 4385440302199806356666085701821736396384016787923843058855448717285540895761252007881353324651502870888671875 := rfl
  have hBridge21 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0) = N3.frac (13054618476264296490350927585266476142963604249177933920372809531023367344490570277935416613055786209703374367381670276) (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13054618476264296490350927585266476142963604249177933920372809531023367344490570277935416613055786209703374367381670276 : Int) * (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) = (26109236952528592980701855170532952285927208498355867840745619062046734688981140555870833226111572419406748734763340552 : Int) * 1 * 314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) = N3.frac (26109236952528592980701855170532952285927208498355867840745619062046734688981140555870833226111572419406748734763340552) (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1322275454148124136335934137731632257683619910744764635482051190523383746675541589337424536773033868146524226505035224187150654907603759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2975099609 : Int) * (480859422495230861399264118037791477792395028072069691565351788696908084378774327653643609839254747185699048773281 : Int) * (1322275454148124136335934137731632257683619910744764635482051190523383746675541589337424536773033868146524226505035224187150654907603759765625 : Int) = (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * 71694576345 * 18443172713445289783111475023691797473074529132218483095104356607288963075265963332716650517408589453692575920681873222207275390625 := rfl
  have hBridge31 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) = N3.frac (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129) (1322275454148124136335934137731632257683619910744764635482051190523383746675541589337424536773033868146524226505035224187150654907603759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (71694576345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2975099609 : Int) * (2975099609 : Int) * (5140112277289033559025 : Int) = (8851217683471952881 : Int) * 71694576345 * 71694576345 := rfl
  have hBridge36 : (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) = N3.frac (8851217683471952881) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G008082F03LogY ^ 2) = (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogY) := pow_two q11EdgeS002G008082F03LogY
  have hBridge38 : (q11EdgeS002G008082F03LogY ^ 2) = N3.frac (8851217683471952881) (5140112277289033559025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5140112277289033559025 - (8851217683471952881 : Int) * 1) * (5140112277289033559025 : Int) = (5131261059605561606144 : Int) * 1 * 5140112277289033559025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2)) = N3.frac (5131261059605561606144) (5140112277289033559025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1322275454148124136335934137731632257683619910744764635482051190523383746675541589337424536773033868146524226505035224187150654907603759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5140112277289033559025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1319998510133907096202056398246135992456790040484437387201378011870110009212061086413456172528083896944110921246779906310970487603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5131261059605561606144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * 5140112277289033559025 * (1319998510133907096202056398246135992456790040484437387201378011870110009212061086413456172528083896944110921246779906310970487603200000000000 : Int) = (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * 1322275454148124136335934137731632257683619910744764635482051190523383746675541589337424536773033868146524226505035224187150654907603759765625 * (5131261059605561606144 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))) = N3.frac (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129) (1319998510133907096202056398246135992456790040484437387201378011870110009212061086413456172528083896944110921246779906310970487603200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1319998510133907096202056398246135992456790040484437387201378011870110009212061086413456172528083896944110921246779906310970487603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * (659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 : Int) = (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * 1 * 1319998510133907096202056398246135992456790040484437387201378011870110009212061086413456172528083896944110921246779906310970487603200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2)))) = N3.frac (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129) (659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G008082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G008082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G008082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G008082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1194714815265 : Int) * 34359738368 - (37334837977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G008082F03LogUp - q11EdgeS002G008082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194714815264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37334837977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1194714815264 : Int) = (1 : Int) * 1099511627776 * (37334837977 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G008082F03LogUp - q11EdgeS002G008082F03LogDown) / q11EdgeS002G008082F03LogDown) = N3.frac (1) (1194714815264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7259991805736489029111310190353747958512345222664405629607579065285605050666335975274008948904461433192610066857289484710337681817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((26109236952528592980701855170532952285927208498355867840745619062046734688981140555870833226111572419406748734763340552 : Int) * 659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 - (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * 314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875) * (7259991805736489029111310190353747958512345222664405629607579065285605050666335975274008948904461433192610066857289484710337681817600000000000 : Int) = (602879898917360469208814985234114568444960184191595870128011251390514234585265279169140085847819544151332875964116009476864723774137293763277 : Int) * 314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 * 659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) = N3.frac (602879898917360469208814985234114568444960184191595870128011251390514234585265279169140085847819544151332875964116009476864723774137293763277) (7259991805736489029111310190353747958512345222664405629607579065285605050666335975274008948904461433192610066857289484710337681817600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G008082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7259991805736489029111310190353747958512345222664405629607579065285605050666335975274008948904461433192610066857289484710337681817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((602879898917360469208814985234114568444960184191595870128011251390514234585265279169140085847819544151332875964116009476864723774137293763277 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7259991805736489029111310190353747958512345222664405629607579065285605050666335975274008948904461433192610066857289484710337681817600000000000) * (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 : Int) = (50320496394707281694328207681335400572602301683881359836751587474910824593552936734365004952128309012879084377493595592873346123559616181489901630433 : Int) * 7259991805736489029111310190353747958512345222664405629607579065285605050666335975274008948904461433192610066857289484710337681817600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogK : Rat) * L2.lo)) = N3.frac (50320496394707281694328207681335400572602301683881359836751587474910824593552936734365004952128309012879084377493595592873346123559616181489901630433) (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((26109236952528592980701855170532952285927208498355867840745619062046734688981140555870833226111572419406748734763340552 : Int) * 659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 + (1430604679849527140113683870461963272803686631190758563196828704499621861344230510101592991058115351203567090397060232747129 : Int) * 314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875) * (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 : Int) = (120575979783472100136423588384742330189201066870957574361823427517440524983099355632164207084178153277275735848530747191068142501892482840023 : Int) * 314412284552503888282212981021571385651019073539567640228910296380660532915774768971834227636146743095914563737841796875 * 659999255066953548101028199123067996228395020242218693600689005935055004606030543206728086264041948472055460623389953155485243801600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) = N3.frac (120575979783472100136423588384742330189201066870957574361823427517440524983099355632164207084178153277275735848530747191068142501892482840023) (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194714815264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((120575979783472100136423588384742330189201066870957574361823427517440524983099355632164207084178153277275735848530747191068142501892482840023 : Int) * 1194714815264 + (1 : Int) * 1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000) * (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 : Int) = (120575979784687451568075873560318778323995952865668051892755623296527282292104699372340272823890538474823338532679227349285866733572482840023 : Int) * 1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 * 1194714815264 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogUp - q11EdgeS002G008082F03LogDown) / q11EdgeS002G008082F03LogDown)) = N3.frac (120575979784687451568075873560318778323995952865668051892755623296527282292104699372340272823890538474823338532679227349285866733572482840023) (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G008082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((120575979784687451568075873560318778323995952865668051892755623296527282292104699372340272823890538474823338532679227349285866733572482840023 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000) * (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 : Int) = (50320496394719150422195130223515404026353426939913612042080354254608957806489061955105218435575505942760244263126022222630236084942451274967225240607 : Int) * 1451998361147297805822262038070749591702469044532881125921515813057121010133267195054801789780892286638522013371457896942067536363520000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogUp - q11EdgeS002G008082F03LogDown) / q11EdgeS002G008082F03LogDown)) + ((q11EdgeS002G008082F03LogK : Rat) * L2.hi)) = N3.frac (50320496394719150422195130223515404026353426939913612042080354254608957806489061955105218435575505942760244263126022222630236084942451274967225240607) (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901921911145 : Int) * 14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 ≤ (50320496394707281694328207681335400572602301683881359836751587474910824593552936734365004952128309012879084377493595592873346123559616181489901630433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2737907996894818560153488924388406996767815372881668793010589468447157081834845935662042462859884501182585750324252850067606991751182583504209707008 rfl
  have hInt114 : (50320496394707281694328207681335400572602301683881359836751587474910824593552936734365004952128309012879084377493595592873346123559616181489901630433 : Int) * 1099511627776 < ((3901921911145 : Int)+1) * 14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11441763498684261574829538791146256984701608890134748452316713393438790282747841516045006265469141735521730786506390674757271293048817416495790292991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogK : Rat) * L2.lo))) = N3.frac (3901921911145) 1099511627776 := root129_rdn_cert (3901921911145 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901921911147 : Int)-1) * 14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 < (50320496394719150422195130223515404026353426939913612042080354254608957806489061955105218435575505942760244263126022222630236084942451274967225240607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608040797906115085214078240055406466984776546263394732251325470449071487491601290725721852594698351101668106381369916597522241980385349835824300031 rfl
  have hInt118 : (50320496394719150422195130223515404026353426939913612042080354254608957806489061955105218435575505942760244263126022222630236084942451274967225240607 : Int) * 1099511627776 ≤ (3901921911147 : Int) * 14179671495579080134983027715534663981469424263016417245327302861885947364582687451707048728329026236704316536830643524824878284800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12571630697672965049768949475479257514484647716753022513075977391436875877091086160981326875734327885602648430449273608227356042819614650164175699968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogUp - q11EdgeS002G008082F03LogDown) / q11EdgeS002G008082F03LogDown)) + ((q11EdgeS002G008082F03LogK : Rat) * L2.hi))) = N3.frac (3901921911147) 1099511627776 := root129_rup_cert (3901921911147 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G008082F03LogPositive.lo = N3.frac (3901921911145) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G008082F03LogPositive.hi = N3.frac (3901921911147) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901921911145 : Int) * 1099511627776 = (3901921911145 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogK : Rat) * L2.lo))) = q11EdgeS002G008082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901921911147 : Int) * 1099511627776 = (3901921911147 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082F03LogY * q11EdgeS002G008082F03LogP6) / ((1 : Rat) - (q11EdgeS002G008082F03LogY ^ 2))))) + ((q11EdgeS002G008082F03LogUp - q11EdgeS002G008082F03LogDown) / q11EdgeS002G008082F03LogDown)) + ((q11EdgeS002G008082F03LogK : Rat) * L2.hi))) = q11EdgeS002G008082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G008082F03LogValue : QI := ⟨((3901921911145 : Rat) / 1099511627776), ((3901921911147 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082F03LogValue_exact : logI q11EdgeS002G008082F03LogArgument = q11EdgeS002G008082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082F03LogArgument q11EdgeS002G008082F03LogK q11EdgeS002G008082F03LogPositive q11EdgeS002G008082F03LogValue q11EdgeS002G008082F03LogK_exact q11EdgeS002G008082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03LogArgument = N3.frac (877323010114801432595172362595700212075858201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (877323010114801432595172362595700212075858201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 877323010114801432595172362595700212075858200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F03LogPositive.lo = N3.frac (3901921911145) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082F03LogPositive.hi = N3.frac (3901921911147) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G008082F03LogValue.lo = N3.frac (3901921911145) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082F03LogValue.hi = N3.frac (3901921911147) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3901921911145 : Int) * 1099511627776 = (3901921911145 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082F03LogPositive.lo = q11EdgeS002G008082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3901921911147 : Int) * 1099511627776 = (3901921911147 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G008082F03LogPositive.hi = q11EdgeS002G008082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082F03AtanMagnitude : Rat := ((9869802956313665841367 : Rat) / 259468804950000000000)
def q11EdgeS002G008082F03AtanReduced : Rat := ((259468804950000000000 : Rat) / 9869802956313665841367)
def q11EdgeS002G008082F03AtanRatio : Rat := ((259468804950000000000 : Rat) / 9869802956313665841367)
def q11EdgeS002G008082F03AtanDown : Rat := ((28905234415 : Rat) / 1099511627776)
def q11EdgeS002G008082F03AtanUp : Rat := ((1806577151 : Rat) / 68719476736)
def q11EdgeS002G008082F03AtanIndex : Nat := 0
theorem q11EdgeS002G008082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082F03AtanArgument = q11EdgeS002G008082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082F03AtanArgument = N3.frac (9869802956313665841367) (259468804950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt5 : (0 : Int) * 259468804950000000000 ≤ (9869802956313665841367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9869802956313665841367 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082F03AtanMagnitude = N3.frac (9869802956313665841367) (259468804950000000000) := rfl
  have hInt8 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9869802956313665841367 : Int) * 259468804950000000000 = (9869802956313665841367 : Int) * 259468804950000000000 := rfl
  have hBridge11 : q11EdgeS002G008082F03AtanArgument = q11EdgeS002G008082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082F03AtanMagnitude = q11EdgeS002G008082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G008082F03AtanMagnitude = N3.frac (9869802956313665841367) (259468804950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt5 : (1 : Int) * 259468804950000000000 < (9869802956313665841367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9610334151363665841366 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259468804950000000000 * (9869802956313665841367 : Int) = (259468804950000000000 : Int) * 1 * (9869802956313665841367 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082F03AtanMagnitude) = N3.frac (259468804950000000000) (9869802956313665841367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082F03AtanReduced = N3.frac (259468804950000000000) (9869802956313665841367) := rfl
  have hInt14 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259468804950000000000 : Int) * 9869802956313665841367 = (259468804950000000000 : Int) * 9869802956313665841367 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082F03AtanMagnitude) = q11EdgeS002G008082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082F03AtanIndex_exact : atIdx q11EdgeS002G008082F03AtanReduced = q11EdgeS002G008082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G008082F03AtanReduced = N3.frac (259468804950000000000) (9869802956313665841367) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9869802956313665841367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9869802956313665841366 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259468804950000000000 : Int) * 8 < (1 : Int) * 9869802956313665841367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7794052516713665841366 rfl
  have hBridge13 : q11EdgeS002G008082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082F03AtanIndex]
theorem q11EdgeS002G008082F03AtanRatio_exact : (q11EdgeS002G008082F03AtanReduced - (q11EdgeS002G008082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082F03AtanReduced * ((q11EdgeS002G008082F03AtanIndex : Rat) / 4)) = q11EdgeS002G008082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G008082F03AtanReduced = N3.frac (259468804950000000000) (9869802956313665841367) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259468804950000000000 : Int) * 1 - (0 : Int) * 9869802956313665841367) * (9869802956313665841367 : Int) = (259468804950000000000 : Int) * 9869802956313665841367 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082F03AtanReduced - ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (259468804950000000000) (9869802956313665841367) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259468804950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9869802956313665841367 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082F03AtanReduced * ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082F03AtanReduced * ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259468804950000000000 : Int) * 1 * (9869802956313665841367 : Int) = (259468804950000000000 : Int) * 9869802956313665841367 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F03AtanReduced - ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F03AtanReduced * ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259468804950000000000) (9869802956313665841367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082F03AtanRatio = N3.frac (259468804950000000000) (9869802956313665841367) := rfl
  have hInt35 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9869802956313665841367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259468804950000000000 : Int) * 9869802956313665841367 = (259468804950000000000 : Int) * 9869802956313665841367 := rfl
  have hBridge38 : ((q11EdgeS002G008082F03AtanReduced - ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F03AtanReduced * ((q11EdgeS002G008082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082F03AtanDown_exact : rdn q11EdgeS002G008082F03AtanRatio = q11EdgeS002G008082F03AtanDown := by
  have hBridge1 : q11EdgeS002G008082F03AtanRatio = N3.frac (259468804950000000000) (9869802956313665841367) := rfl
  have hInt2 : 0 < (9869802956313665841367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28905234415 : Int) * 9869802956313665841367 ≤ (259468804950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5561430878508660954695 rfl
  have hInt4 : (259468804950000000000 : Int) * 1099511627776 < ((28905234415 : Int)+1) * 9869802956313665841367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4308372077805004886671 rfl
  have hBridge5 : (rdn q11EdgeS002G008082F03AtanRatio) = N3.frac (28905234415) 1099511627776 := root129_rdn_cert (28905234415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28905234415 : Int) * 1099511627776 = (28905234415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082F03AtanRatio) = q11EdgeS002G008082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082F03AtanUp_exact : rup q11EdgeS002G008082F03AtanRatio = q11EdgeS002G008082F03AtanUp := by
  have hBridge1 : q11EdgeS002G008082F03AtanRatio = N3.frac (259468804950000000000) (9869802956313665841367) := rfl
  have hInt2 : 0 < (9869802956313665841367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28905234416 : Int)-1) * 9869802956313665841367 < (259468804950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5561430878508660954694 rfl
  have hInt4 : (259468804950000000000 : Int) * 1099511627776 ≤ (28905234416 : Int) * 9869802956313665841367 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308372077805004886672 rfl
  have hBridge5 : (rup q11EdgeS002G008082F03AtanRatio) = N3.frac (28905234416) 1099511627776 := root129_rup_cert (28905234416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F03AtanUp = N3.frac (1806577151) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28905234416 : Int) * 68719476736 = (1806577151 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082F03AtanRatio) = q11EdgeS002G008082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082F03AtanH0 : Rat := ((1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G008082F03AtanH1 : Rat := ((493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G008082F03AtanH2 : Rat := ((1223820894635802176591499762726313056141854891302168078631490781947201065893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G008082F03AtanH3 : Rat := ((144610930474942652297905045129699066099954069260799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G008082F03AtanH4 : Rat := ((13290664402571646018237911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F03AtanP1 : Rat := ((835512576586100392225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082F03AtanP2 : Rat := ((698081265633544273348553912966298840450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082F03AtanP3 : Rat := ((583255676915968551428243137423842207896820958154674008246390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082F03AtanP4 : Rat := ((487317453428531000946706949261174793724178915073436642975241822246222429753062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082F03AtanP5 : Rat := ((407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082F03AtanP6 : Rat := ((340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082F03AtanH6_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 6 0 = q11EdgeS002G008082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082F03AtanH5_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 5 1 = q11EdgeS002G008082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-835512576586100392225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH6)) = q11EdgeS002G008082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F03AtanDown ^ 2) 5 0 q11EdgeS002G008082F03AtanH6 q11EdgeS002G008082F03AtanH5 q11EdgeS002G008082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e1c3f5cd01a981d0 : q11EdgeS002G008082F03AtanH4 = N3.frac (13290664402571646018237911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanH4_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 4 2 = q11EdgeS002G008082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH4 = N3.frac (13290664402571646018237911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1c3f5cd01a981d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-835512576586100392225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-835512576586100392225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH5) = N3.frac (-835512576586100392225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-835512576586100392225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290664402571646018237911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH5)) = N3.frac (13290664402571646018237911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290664402571646018237911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290664402571646018237911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH5)) = q11EdgeS002G008082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F03AtanDown ^ 2) 4 1 q11EdgeS002G008082F03AtanH5 q11EdgeS002G008082F03AtanH4 q11EdgeS002G008082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f1524219b4d55186 : q11EdgeS002G008082F03AtanH3 = N3.frac (144610930474942652297905045129699066099954069260799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanH3_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 3 3 = q11EdgeS002G008082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH3 = N3.frac (144610930474942652297905045129699066099954069260799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1524219b4d55186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F03AtanH4 = N3.frac (13290664402571646018237911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1c3f5cd01a981d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-835512576586100392225 : Int) * (13290664402571646018237911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11104517259533800608536187030421835140464641975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH4) = N3.frac (-11104517259533800608536187030421835140464641975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11104517259533800608536187030421835140464641975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144610930474942652297905045129699066099954069260799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH4)) = N3.frac (144610930474942652297905045129699066099954069260799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144610930474942652297905045129699066099954069260799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144610930474942652297905045129699066099954069260799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH4)) = q11EdgeS002G008082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F03AtanDown ^ 2) 3 2 q11EdgeS002G008082F03AtanH4 q11EdgeS002G008082F03AtanH3 q11EdgeS002G008082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0648e8985020284a : q11EdgeS002G008082F03AtanH2 = N3.frac (1223820894635802176591499762726313056141854891302168078631490781947201065893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanH2_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 2 4 = q11EdgeS002G008082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH2 = N3.frac (1223820894635802176591499762726313056141854891302168078631490781947201065893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0648e8985020284a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F03AtanH3 = N3.frac (144610930474942652297905045129699066099954069260799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1524219b4d55186
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-835512576586100392225 : Int) * (144610930474942652297905045129699066099954069260799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-120824251123632761945081057705895065318289846527171869356463109716887775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH3) = N3.frac (-120824251123632761945081057705895065318289846527171869356463109716887775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-120824251123632761945081057705895065318289846527171869356463109716887775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223820894635802176591499762726313056141854891302168078631490781947201065893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH3)) = N3.frac (1223820894635802176591499762726313056141854891302168078631490781947201065893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223820894635802176591499762726313056141854891302168078631490781947201065893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223820894635802176591499762726313056141854891302168078631490781947201065893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH3)) = q11EdgeS002G008082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F03AtanDown ^ 2) 2 3 q11EdgeS002G008082F03AtanH3 q11EdgeS002G008082F03AtanH2 q11EdgeS002G008082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c73174a9e5886d6 : q11EdgeS002G008082F03AtanH1 = N3.frac (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanH1_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 1 5 = q11EdgeS002G008082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH1 = N3.frac (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c73174a9e5886d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F03AtanH2 = N3.frac (1223820894635802176591499762726313056141854891302168078631490781947201065893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0648e8985020284a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-835512576586100392225 : Int) * (1223820894635802176591499762726313056141854891302168078631490781947201065893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-204503549791413112949912984137327465810880063836590808558720573964750329417986532865765073976385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH2) = N3.frac (-204503549791413112949912984137327465810880063836590808558720573964750329417986532865765073976385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-204503549791413112949912984137327465810880063836590808558720573964750329417986532865765073976385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH2)) = N3.frac (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH2)) = q11EdgeS002G008082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F03AtanDown ^ 2) 1 4 q11EdgeS002G008082F03AtanH2 q11EdgeS002G008082F03AtanH1 q11EdgeS002G008082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c74e30fb50924196 : q11EdgeS002G008082F03AtanH0 = N3.frac (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanH0_exact : hsum (-q11EdgeS002G008082F03AtanDown ^ 2) 0 6 = q11EdgeS002G008082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge8 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (-835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F03AtanH0 = N3.frac (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c74e30fb50924196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F03AtanH1 = N3.frac (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c73174a9e5886d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-835512576586100392225 : Int) * (493208501747938815920300101141029211007413864600550199049207890832968006325909980522438477008372671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-412081906089590559103131286293591818998516303722148461250201950242922451583712873838904518491025525703249363082070882975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH1) = N3.frac (-412081906089590559103131286293591818998516303722148461250201950242922451583712873838904518491025525703249363082070882975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-412081906089590559103131286293591818998516303722148461250201950242922451583712873838904518491025525703249363082070882975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH1)) = N3.frac (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F03AtanDown ^ 2)) * q11EdgeS002G008082F03AtanH1)) = q11EdgeS002G008082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F03AtanDown ^ 2) 0 5 q11EdgeS002G008082F03AtanH1 q11EdgeS002G008082F03AtanH0 q11EdgeS002G008082F03AtanH1_exact hBridge33
theorem q11EdgeS002G008082F03AtanP0_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fd0debbae005042 : q11EdgeS002G008082F03AtanP1 = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanP1_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP1 = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fd0debbae005042
  have hBridge2 : q11EdgeS002G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge10 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (835512576586100392225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03AtanP0 * (q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (835512576586100392225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (835512576586100392225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F03AtanP0 * (q11EdgeS002G008082F03AtanDown ^ 2)) = q11EdgeS002G008082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03AtanDown ^ 2) 0 q11EdgeS002G008082F03AtanP0 q11EdgeS002G008082F03AtanP1 q11EdgeS002G008082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a15ceb77dd75ff84 : q11EdgeS002G008082F03AtanP2 = N3.frac (698081265633544273348553912966298840450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanP2_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP2 = N3.frac (698081265633544273348553912966298840450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a15ceb77dd75ff84
  have hBridge2 : q11EdgeS002G008082F03AtanP1 = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fd0debbae005042
  have hBridge3 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge10 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (835512576586100392225 : Int) * (835512576586100392225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (698081265633544273348553912966298840450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03AtanP1 * (q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (698081265633544273348553912966298840450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (698081265633544273348553912966298840450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (698081265633544273348553912966298840450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F03AtanP1 * (q11EdgeS002G008082F03AtanDown ^ 2)) = q11EdgeS002G008082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03AtanDown ^ 2) 1 q11EdgeS002G008082F03AtanP1 q11EdgeS002G008082F03AtanP2 q11EdgeS002G008082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a39933ff94b059fa : q11EdgeS002G008082F03AtanP3 = N3.frac (583255676915968551428243137423842207896820958154674008246390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanP3_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP3 = N3.frac (583255676915968551428243137423842207896820958154674008246390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a39933ff94b059fa
  have hBridge2 : q11EdgeS002G008082F03AtanP2 = N3.frac (698081265633544273348553912966298840450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a15ceb77dd75ff84
  have hBridge3 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge10 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (698081265633544273348553912966298840450625 : Int) * (835512576586100392225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (583255676915968551428243137423842207896820958154674008246390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03AtanP2 * (q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (583255676915968551428243137423842207896820958154674008246390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (583255676915968551428243137423842207896820958154674008246390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (583255676915968551428243137423842207896820958154674008246390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F03AtanP2 * (q11EdgeS002G008082F03AtanDown ^ 2)) = q11EdgeS002G008082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03AtanDown ^ 2) 2 q11EdgeS002G008082F03AtanP2 q11EdgeS002G008082F03AtanP3 q11EdgeS002G008082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d672f633033b6851 : q11EdgeS002G008082F03AtanP4 = N3.frac (487317453428531000946706949261174793724178915073436642975241822246222429753062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanP4_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP4 = N3.frac (487317453428531000946706949261174793724178915073436642975241822246222429753062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d672f633033b6851
  have hBridge2 : q11EdgeS002G008082F03AtanP3 = N3.frac (583255676915968551428243137423842207896820958154674008246390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a39933ff94b059fa
  have hBridge3 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge10 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (583255676915968551428243137423842207896820958154674008246390625 : Int) * (835512576586100392225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (487317453428531000946706949261174793724178915073436642975241822246222429753062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03AtanP3 * (q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (487317453428531000946706949261174793724178915073436642975241822246222429753062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487317453428531000946706949261174793724178915073436642975241822246222429753062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (487317453428531000946706949261174793724178915073436642975241822246222429753062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F03AtanP3 * (q11EdgeS002G008082F03AtanDown ^ 2)) = q11EdgeS002G008082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03AtanDown ^ 2) 3 q11EdgeS002G008082F03AtanP3 q11EdgeS002G008082F03AtanP4 q11EdgeS002G008082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_186f76c48af40e1c : q11EdgeS002G008082F03AtanP5 = N3.frac (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanP5_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP5 = N3.frac (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_186f76c48af40e1c
  have hBridge2 : q11EdgeS002G008082F03AtanP4 = N3.frac (487317453428531000946706949261174793724178915073436642975241822246222429753062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d672f633033b6851
  have hBridge3 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge10 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487317453428531000946706949261174793724178915073436642975241822246222429753062890625 : Int) * (835512576586100392225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03AtanP4 * (q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F03AtanP4 * (q11EdgeS002G008082F03AtanDown ^ 2)) = q11EdgeS002G008082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03AtanDown ^ 2) 4 q11EdgeS002G008082F03AtanP4 q11EdgeS002G008082F03AtanP5 q11EdgeS002G008082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a1dd5844712b255 : q11EdgeS002G008082F03AtanP6 = N3.frac (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanP6_exact : (q11EdgeS002G008082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G008082F03AtanP6 = N3.frac (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a1dd5844712b255
  have hBridge2 : q11EdgeS002G008082F03AtanP5 = N3.frac (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_186f76c48af40e1c
  have hBridge3 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28905234415 : Int) * (28905234415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (835512576586100392225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F03AtanDown ^ 2) = (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanDown) := pow_two q11EdgeS002G008082F03AtanDown
  have hBridge10 : (q11EdgeS002G008082F03AtanDown ^ 2) = N3.frac (835512576586100392225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407159861129448919089391752554742237974865079383917009335652780254351931534695316238962670090404775390625 : Int) * (835512576586100392225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F03AtanP5 * (q11EdgeS002G008082F03AtanDown ^ 2)) = N3.frac (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F03AtanP5 * (q11EdgeS002G008082F03AtanDown ^ 2)) = q11EdgeS002G008082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F03AtanDown ^ 2) 5 q11EdgeS002G008082F03AtanP5 q11EdgeS002G008082F03AtanP6 q11EdgeS002G008082F03AtanP5_exact hBridge19
def q11EdgeS002G008082F03AtanSeries : QI := ⟨((812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Rat) / (9009 * 2 ^ 520)), ((812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G008082F03AtanShifted : QI := ⟨((812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Rat) / (9009 * 2 ^ 520)), ((812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G008082F03AtanPositive : QI := ⟨((4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G008082F03AtanValue : QI := ⟨((424552561999 : Rat) / 274877906944), ((849105123999 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c6970044e5a4c221 : q11EdgeS002G008082F03AtanSeries.lo = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ebfa8cfcb588db6 : q11EdgeS002G008082F03AtanSeries.hi = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanSeries_exact : atser q11EdgeS002G008082F03AtanRatio = q11EdgeS002G008082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082F03AtanRatio q11EdgeS002G008082F03AtanDown q11EdgeS002G008082F03AtanUp q11EdgeS002G008082F03AtanH0 q11EdgeS002G008082F03AtanP6 q11EdgeS002G008082F03AtanSeries
    q11EdgeS002G008082F03AtanDown_exact q11EdgeS002G008082F03AtanUp_exact q11EdgeS002G008082F03AtanH0_exact q11EdgeS002G008082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03AtanDown = N3.frac (28905234415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082F03AtanUp = N3.frac (1806577151) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G008082F03AtanH0 = N3.frac (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c74e30fb50924196
  have hBridge7 : q11EdgeS002G008082F03AtanP6 = N3.frac (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a1dd5844712b255
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28905234415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28905234415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (28905234415 : Int) * (1789087083608138062072448854911793637091487598126929745930396732132425879606087235004505325304644491659377648814031942026593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (51713981540541934685887954864323719228234887824924219230354509816237732872626519388744420009046580319652823271981140025576360828798095 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanH0) = N3.frac (51713981540541934685887954864323719228234887824924219230354509816237732872626519388744420009046580319652823271981140025576360828798095) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28905234415 : Int) * (340187184654704690155039820426562064275399117189343706158616823600350598710616319381621603098598679536442015065458340087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) = N3.frac (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) / (13 : Rat)) = N3.frac (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((51713981540541934685887954864323719228234887824924219230354509816237732872626519388744420009046580319652823271981140025576360828798095 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanH0) - ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) / (13 : Rat))) = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((51713981540541934685887954864323719228234887824924219230354509816237732872626519388744420009046580319652823271981140025576360828798095 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9833190317423129901531368703089281760426708600042035766519698458330838331915961460850280280393085190010319980522034889657270218505859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (812738777752661004564013470323011906466472430874441910067809874875450875990531146535312793327499225480241241979076713287413398589794679259034982715815656498235 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanH0) + ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) / (13 : Rat))) = N3.frac (812738777752661004564013470323011906466472430874441910067809874875450875990531146535312793327499225480241241979076713287413398589794679259034982715815656498235) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1806577151 : Int) * 1099511627776 - (28905234415 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082F03AtanUp - q11EdgeS002G008082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((812738777752661004564013470323011906466472430874441910067809874875450875990531146535312793327499225480241241979076713287413398589794679259034982715815656498235 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanH0) + ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F03AtanUp - q11EdgeS002G008082F03AtanDown)) = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082F03AtanSeries.lo = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6970044e5a4c221
  have hBridge52 : q11EdgeS002G008082F03AtanSeries.hi = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ebfa8cfcb588db6
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanH0) - ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) / (13 : Rat))) = q11EdgeS002G008082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanH0) + ((q11EdgeS002G008082F03AtanDown * q11EdgeS002G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F03AtanUp - q11EdgeS002G008082F03AtanDown)) = q11EdgeS002G008082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_829c853c1caad5f4 : q11EdgeS002G008082F03AtanShifted.lo = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33e97800111ce56e : q11EdgeS002G008082F03AtanShifted.hi = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanShifted_exact : atanS q11EdgeS002G008082F03AtanReduced = q11EdgeS002G008082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082F03AtanReduced q11EdgeS002G008082F03AtanRatio q11EdgeS002G008082F03AtanIndex q11EdgeS002G008082F03AtanSeries q11EdgeS002G008082F03AtanShifted
    q11EdgeS002G008082F03AtanIndex_exact q11EdgeS002G008082F03AtanRatio_exact q11EdgeS002G008082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03AtanSeries.lo = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6970044e5a4c221
  have hBridge5 : q11EdgeS002G008082F03AtanSeries.hi = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ebfa8cfcb588db6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082F03AtanSeries.lo) = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082F03AtanSeries.hi) = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082F03AtanShifted.lo = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_829c853c1caad5f4
  have hBridge17 : q11EdgeS002G008082F03AtanShifted.hi = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33e97800111ce56e
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082F03AtanSeries.lo) = q11EdgeS002G008082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082F03AtanSeries.hi) = q11EdgeS002G008082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_81191ad733c1ea34 : q11EdgeS002G008082F03AtanPositive.lo = N3.frac (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b59fa0e4167dfff : q11EdgeS002G008082F03AtanPositive.hi = N3.frac (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F03AtanPositive_exact : atanP q11EdgeS002G008082F03AtanMagnitude = q11EdgeS002G008082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082F03AtanMagnitude q11EdgeS002G008082F03AtanReduced q11EdgeS002G008082F03AtanShifted q11EdgeS002G008082F03AtanPositive
    q11EdgeS002G008082F03AtanReduced_exact q11EdgeS002G008082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03AtanMagnitude = N3.frac (9869802956313665841367) (259468804950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt7 : (1 : Int) * 259468804950000000000 < (9869802956313665841367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9610334151363665841366 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082F03AtanShifted.lo = N3.frac (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_829c853c1caad5f4
  have hBridge24 : q11EdgeS002G008082F03AtanShifted.hi = N3.frac (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33e97800111ce56e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (812738777780784837253810244335528715909679066122931030735078599973541021039796120530340061799163063162740241147255594109886150855459770071929690878140024693819 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F03AtanShifted.hi) = N3.frac (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (812738777752661004550384668543063448422949953851960165547858456755792614418134844472066251399463702895502753510451897214059095096791138901970006192966535404485 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F03AtanShifted.lo) = N3.frac (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082F03AtanPositive.lo = N3.frac (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81191ad733c1ea34
  have hBridge46 : q11EdgeS002G008082F03AtanPositive.hi = N3.frac (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b59fa0e4167dfff
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F03AtanShifted.hi) = q11EdgeS002G008082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F03AtanShifted.lo) = q11EdgeS002G008082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082F03AtanValue_exact : atanI q11EdgeS002G008082F03AtanArgument = q11EdgeS002G008082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082F03AtanArgument q11EdgeS002G008082F03AtanMagnitude q11EdgeS002G008082F03AtanPositive q11EdgeS002G008082F03AtanValue
    q11EdgeS002G008082F03AtanMagnitude_exact q11EdgeS002G008082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03AtanArgument = N3.frac (9869802956313665841367) (259468804950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt7 : (0 : Int) * 259468804950000000000 ≤ (9869802956313665841367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9869802956313665841367 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F03AtanPositive.lo = N3.frac (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81191ad733c1ea34
  have hBridge10 : q11EdgeS002G008082F03AtanPositive.hi = N3.frac (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b59fa0e4167dfff
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698210247996 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 609420396034458843929134081231565704097532759505395452132276408807415621289029569330367364322256447247529385491706524054557063733110271391730562175041419200112748749737951232 rfl
  have hInt13 : (4554765785860405275386129461243595827945403558586124097251167286107310427579208309139356910575060948923325256142405893186446654205736953094031219361720682396562451017962405557 : Int) * 1099511627776 < ((1698210247996 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2339577202619175366765748516640418372134440059774801616713220784710391315891941737163970661854150607929704428238812343917646762689077879210013108330227419199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G008082F03AtanPositive.lo) = N3.frac (1698210247996) 1099511627776 := root129_rdn_cert (1698210247996 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698210247998 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 609420413675828039466120000472084757027318760303493808268941316503000885980128069911318666785425992139183992210517731561480994744080061191613820534352504505878453218101428223 rfl
  have hInt17 : (4554765785863087373093690761625519210207863215589362922469670379804403056316157092948807079828197876404134261607303173603917892526276738364254909839082085613840235227422343499 : Int) * 1099511627776 ≤ (1698210247998 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2339577184977806171228762597399899319204654058976703260576555877014806051200843236583019359390981063038049821520001136410722831678108089410129849970916333894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G008082F03AtanPositive.hi) = N3.frac (1698210247998) 1099511627776 := root129_rup_cert (1698210247998 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082F03AtanValue.lo = N3.frac (424552561999) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G008082F03AtanValue.hi = N3.frac (849105123999) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698210247996 : Int) * 274877906944 = (424552561999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082F03AtanPositive.lo) = q11EdgeS002G008082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698210247998 : Int) * 549755813888 = (849105123999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082F03AtanPositive.hi) = q11EdgeS002G008082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082F03 : EV := ⟨⟨((2641074645715 : Rat) / 549755813888), ((5282149291437 : Rat) / 1099511627776)⟩, ⟨((3901921911145 : Rat) / 2199023255552), ((3901921911147 : Rat) / 2199023255552)⟩, ⟨((424552561999 : Rat) / 274877906944), ((849105123999 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G008082F03AtU_exact : edge q11EdgeS002G008082F03U q11EdgeS002G008082Y = q11EdgeS002G008082F03 := by
  refine q11Edge082_exact q11EdgeS002G008082F03U q11EdgeS002G008082Y q11EdgeS002G008082F03LogArgument q11EdgeS002G008082F03AtanArgument q11EdgeS002G008082F03LogValue q11EdgeS002G008082F03AtanValue q11EdgeS002G008082F03
    q11EdgeS002G008082F03LogArgument_exact q11EdgeS002G008082F03AtanArgument_exact q11EdgeS002G008082F03LogValue_exact q11EdgeS002G008082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F03U = N3.frac (29609408868940997524101) (5023108504669233245000) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (5023108504669233245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023108504669233244999 rfl
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (29609408868940997524101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29609408868940997524101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082F03LogValue.lo = N3.frac (3901921911145) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082F03LogValue.hi = N3.frac (3901921911147) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3901921911145 : Int) * (2199023255552 : Int) = (3901921911145 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) = N3.frac (3901921911145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3901921911147 : Int) * (2199023255552 : Int) = (3901921911147 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) = N3.frac (3901921911147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082F03AtanValue.lo = N3.frac (424552561999) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G008082F03AtanValue.hi = N3.frac (849105123999) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3901921911145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702898655593 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702898655593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29609408868940997524101 : Int) * (1702898655593 : Int) * (11045932416928675883351529226240000 : Int) = (50421822555823075417431934515946893 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) - (1 : Rat))) = N3.frac (50421822555823075417431934515946893) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157408675181382008467095552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (424552561999 : Int) * (2157408675181382008467095552 : Int) = (516366308907849905133046875 : Int) * 1004621700933846649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.lo) = N3.frac (516366308907849905133046875) (2157408675181382008467095552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157408675181382008467095552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50421822555823075417431934515946893 : Int) * 2157408675181382008467095552 + (516366308907849905133046875 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (53065618057431266931713134515946893 : Int) * 11045932416928675883351529226240000 * 2157408675181382008467095552 := rfl
  have hBridge57 : ((q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.lo)) = N3.frac (53065618057431266931713134515946893) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3901921911147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702898655595 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702898655595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29609408868940997524101 : Int) * (1702898655595 : Int) * (2209186483385735176670305845248000 : Int) = (10084364511176458847033963302199019 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) - (1 : Rat))) = N3.frac (10084364511176458847033963302199019) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (849105123999 : Int) * (4314817350362764016934191104 : Int) = (1032732617816916070289296875 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.hi) = N3.frac (1032732617816916070289296875) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10084364511176458847033963302199019 : Int) * 4314817350362764016934191104 + (1032732617816916070289296875 : Int) * 2209186483385735176670305845248000) * (2209186483385735176670305845248000 : Int) = (10613123611498719875022083302199019 : Int) * 2209186483385735176670305845248000 * 4314817350362764016934191104 := rfl
  have hBridge77 : ((q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.hi)) = N3.frac (10613123611498719875022083302199019) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5282149291430 : Int) * 11045932416928675883351529226240000 ≤ (53065618057431266931713134515946893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2278703232460131917465989276499968 rfl
  have hInt80 : (53065618057431266931713134515946893 : Int) * 1099511627776 < ((5282149291430 : Int)+1) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8767229184468543965885539949740031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.lo))) = N3.frac (5282149291430) 1099511627776 := root129_rdn_cert (5282149291430 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2209186483385735176670305845248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5282149291437 : Int)-1) * 2209186483385735176670305845248000 < (10613123611498719875022083302199019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 907671006777797289380433304223743 rfl
  have hInt84 : (10613123611498719875022083302199019 : Int) * 1099511627776 ≤ (5282149291437 : Int) * 2209186483385735176670305845248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1301515476607937887289872541024256 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.hi))) = N3.frac (5282149291437) 1099511627776 := root129_rup_cert (5282149291437 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082F03.g.lo = N3.frac (2641074645715) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5282149291430 : Int) * 549755813888 = (2641074645715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.lo))) = q11EdgeS002G008082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082F03.g.hi = N3.frac (5282149291437) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5282149291437 : Int) * 1099511627776 = (5282149291437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F03AtanValue.hi))) = q11EdgeS002G008082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082F03.l.lo = N3.frac (3901921911145) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3901921911145 : Int) * 2199023255552 = (3901921911145 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.lo) = q11EdgeS002G008082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082F03.l.hi = N3.frac (3901921911147) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3901921911147 : Int) * 2199023255552 = (3901921911147 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F03LogValue.hi) = q11EdgeS002G008082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082F03.a.lo = N3.frac (424552561999) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424552561999 : Int) * 274877906944 = (424552561999 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G008082F03AtanValue.lo = q11EdgeS002G008082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082F03.a.hi = N3.frac (849105123999) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849105123999 : Int) * 549755813888 = (849105123999 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G008082F03AtanValue.hi = q11EdgeS002G008082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082F03_exact : edge (q11EdgeS002G008082X + frequencyEdge 3) q11EdgeS002G008082Y = q11EdgeS002G008082F03 := by
  rw [q11EdgeS002G008082F03U_exact]
  exact q11EdgeS002G008082F03AtU_exact

end Li2Lean.P0.Q11Data
end
