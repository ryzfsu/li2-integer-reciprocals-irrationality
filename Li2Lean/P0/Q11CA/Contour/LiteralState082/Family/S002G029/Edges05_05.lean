/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G029.Coordinates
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
def q11EdgeS002G029082P05U : Rat := ((14884126506315275893 : Rat) / 9834832587480222500)
def q11EdgeS002G029082P05LogArgument : Rat := ((225081474878507086175886544854706947449 : Rat) / 96723932023762928353251828649506250000)
def q11EdgeS002G029082P05AtanArgument : Rat := ((14884126506315275893 : Rat) / 1882618660937500000)
theorem q11EdgeS002G029082P05U_exact : q11EdgeS002G029082X - pinnedEdge 5 = q11EdgeS002G029082P05U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (28 : Int) * 19669665174960445000) * (9834832587480222500 : Int) = (14884126506315275893 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 5) = N3.frac (14884126506315275893) (9834832587480222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P05U = N3.frac (14884126506315275893) (9834832587480222500) := rfl
  have hInt9 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14884126506315275893 : Int) * 9834832587480222500 = (14884126506315275893 : Int) * 9834832587480222500 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 5) = q11EdgeS002G029082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P05LogArgument_exact : q11EdgeS002G029082P05U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P05LogArgument := by
  have hBridge1 : q11EdgeS002G029082P05U = N3.frac (14884126506315275893) (9834832587480222500) := rfl
  have hInt2 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14884126506315275893 : Int) * (14884126506315275893 : Int) * (96723932023762928353251828649506250000 : Int) = (221537221855996980587507638604706947449 : Int) * 9834832587480222500 * 9834832587480222500 := rfl
  have hBridge6 : (q11EdgeS002G029082P05U * q11EdgeS002G029082P05U) = N3.frac (221537221855996980587507638604706947449) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05U ^ 2) = (q11EdgeS002G029082P05U * q11EdgeS002G029082P05U) := pow_two q11EdgeS002G029082P05U
  have hBridge8 : (q11EdgeS002G029082P05U ^ 2) = N3.frac (221537221855996980587507638604706947449) (96723932023762928353251828649506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((221537221855996980587507638604706947449 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 96723932023762928353251828649506250000) * (96723932023762928353251828649506250000 : Int) = (225081474878507086175886544854706947449 : Int) * 96723932023762928353251828649506250000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P05U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (225081474878507086175886544854706947449) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P05LogArgument = N3.frac (225081474878507086175886544854706947449) (96723932023762928353251828649506250000) := rfl
  have hInt23 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225081474878507086175886544854706947449 : Int) * 96723932023762928353251828649506250000 = (225081474878507086175886544854706947449 : Int) * 96723932023762928353251828649506250000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P05U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P05AtanArgument_exact : q11EdgeS002G029082P05U / q11EdgeS002G029082Y = q11EdgeS002G029082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P05U = N3.frac (14884126506315275893) (9834832587480222500) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14884126506315275893 : Int) * 3933933034992089 * (1882618660937500000 : Int) = (14884126506315275893 : Int) * 9834832587480222500 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P05U / q11EdgeS002G029082Y) = N3.frac (14884126506315275893) (1882618660937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P05AtanArgument = N3.frac (14884126506315275893) (1882618660937500000) := rfl
  have hInt10 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14884126506315275893 : Int) * 1882618660937500000 = (14884126506315275893 : Int) * 1882618660937500000 := rfl
  have hBridge13 : (q11EdgeS002G029082P05U / q11EdgeS002G029082Y) = q11EdgeS002G029082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P05LogK : Int := 1
def q11EdgeS002G029082P05LogDown : Rat := ((1279309544431 : Rat) / 1099511627776)
def q11EdgeS002G029082P05LogUp : Rat := ((79956846527 : Rat) / 68719476736)
def q11EdgeS002G029082P05LogY : Rat := ((179797916655 : Rat) / 2378821172207)
theorem q11EdgeS002G029082P05LogK_exact : logRed q11EdgeS002G029082P05LogArgument = q11EdgeS002G029082P05LogK := by
  have hBridge1 : q11EdgeS002G029082P05LogArgument = N3.frac (225081474878507086175886544854706947449) (96723932023762928353251828649506250000) := rfl
  have hInt2 : (96723932023762928353251828649506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10827622788376234480963856043150425049 : Int) * 225081474878507086175886544854706947449 + (-25196425079546139890690866620244499225 : Int) * 96723932023762928353251828649506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P05LogArgument.num = (225081474878507086175886544854706947449 : Int) ∧ q11EdgeS002G029082P05LogArgument.den = (96723932023762928353251828649506250000 : Nat) := N3.canonical hInt2 (10827622788376234480963856043150425049) (-25196425079546139890690866620244499225) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 225081474878507086175886544854706947449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (225081474878507086175886544854706947449 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 225081474878507086175886544854706947449 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96723932023762928353251828649506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96723932023762928353251828649506250000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96723932023762928353251828649506250000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (193447864047525856706503657299012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225081474878507086175886544854706947449 : Int) * 1 * (193447864047525856706503657299012500000 : Int) = (225081474878507086175886544854706947449 : Int) * 96723932023762928353251828649506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P05LogArgument / pow2z (1 : Int)) = N3.frac (225081474878507086175886544854706947449) (193447864047525856706503657299012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (193447864047525856706503657299012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193447864047525856706503657299012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (225081474878507086175886544854706947449 : Int) * 3 ≤ (4 : Int) * 193447864047525856706503657299012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98547031554582168298354994631929157653 rfl
  have hBridge42 : (q11EdgeS002G029082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (193447864047525856706503657299012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193447864047525856706503657299012499999 rfl
  have hInt45 : (2 : Int) * 193447864047525856706503657299012500000 ≤ (225081474878507086175886544854706947449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288348696540469545114652319966095842347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 225081474878507086175886544854706947449 : Int) - (Nat.log2 96723932023762928353251828649506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G029082P05LogDown_exact : rdn (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK) = q11EdgeS002G029082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogArgument = N3.frac (225081474878507086175886544854706947449) (96723932023762928353251828649506250000) := rfl
  have hInt10 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193447864047525856706503657299012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225081474878507086175886544854706947449 : Int) * 1 * (193447864047525856706503657299012500000 : Int) = (225081474878507086175886544854706947449 : Int) * 96723932023762928353251828649506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK) = N3.frac (225081474878507086175886544854706947449) (193447864047525856706503657299012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193447864047525856706503657299012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1279309544431 : Int) * 193447864047525856706503657299012500000 ≤ (225081474878507086175886544854706947449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99850682109542079060243883931693243424 rfl
  have hInt18 : (225081474878507086175886544854706947449 : Int) * 1099511627776 < ((1279309544431 : Int)+1) * 193447864047525856706503657299012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93597181937983777646259773367319256575 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK)) = N3.frac (1279309544431) 1099511627776 := root129_rdn_cert (1279309544431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P05LogDown = N3.frac (1279309544431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279309544431 : Int) * 1099511627776 = (1279309544431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK)) = q11EdgeS002G029082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P05LogUp_exact : rup (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK) = q11EdgeS002G029082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogArgument = N3.frac (225081474878507086175886544854706947449) (96723932023762928353251828649506250000) := rfl
  have hInt10 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193447864047525856706503657299012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225081474878507086175886544854706947449 : Int) * 1 * (193447864047525856706503657299012500000 : Int) = (225081474878507086175886544854706947449 : Int) * 96723932023762928353251828649506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK) = N3.frac (225081474878507086175886544854706947449) (193447864047525856706503657299012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193447864047525856706503657299012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1279309544432 : Int)-1) * 193447864047525856706503657299012500000 < (225081474878507086175886544854706947449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99850682109542079060243883931693243423 rfl
  have hInt18 : (225081474878507086175886544854706947449 : Int) * 1099511627776 ≤ (1279309544432 : Int) * 193447864047525856706503657299012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93597181937983777646259773367319256576 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK)) = N3.frac (1279309544432) 1099511627776 := root129_rup_cert (1279309544432 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P05LogUp = N3.frac (79956846527) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279309544432 : Int) * 68719476736 = (79956846527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P05LogArgument / pow2z q11EdgeS002G029082P05LogK)) = q11EdgeS002G029082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P05LogY_exact : logCoordinate q11EdgeS002G029082P05LogDown = q11EdgeS002G029082P05LogY := by
  have hBridge1 : q11EdgeS002G029082P05LogDown = N3.frac (1279309544431) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1279309544431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (179797916655 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P05LogDown - (1 : Rat)) = N3.frac (179797916655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1279309544431 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2378821172207 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P05LogDown + (1 : Rat)) = N3.frac (2378821172207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179797916655 : Int) * 1099511627776 * (2378821172207 : Int) = (179797916655 : Int) * 1099511627776 * (2378821172207 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P05LogDown - (1 : Rat)) / (q11EdgeS002G029082P05LogDown + (1 : Rat))) = N3.frac (179797916655) (2378821172207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P05LogDown = ((q11EdgeS002G029082P05LogDown - (1 : Rat)) / (q11EdgeS002G029082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P05LogDown = N3.frac (179797916655) (2378821172207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt23 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179797916655 : Int) * 2378821172207 = (179797916655 : Int) * 2378821172207 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P05LogDown = q11EdgeS002G029082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P05LogH0 : Rat := ((63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164 : Rat) / 63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739)
def q11EdgeS002G029082P05LogH1 : Rat := ((11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171 : Rat) / 33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833)
def q11EdgeS002G029082P05LogH2 : Rat := ((2001427604047986086369209658592189700593369110775491238441241008280523029664 : Rat) / 9966288634414318885637157888329305345544372183485928290864337638362784052695)
def q11EdgeS002G029082P05LogH3 : Rat := ((353813379849515664550620086016300194716156836581111 : Rat) / 2465686775907913835401950481597165376492734796001677)
def q11EdgeS002G029082P05LogH4 : Rat := ((62537637480244445979260564 : Rat) / 560220226764688269375834051)
def q11EdgeS002G029082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P05LogP1 : Rat := ((32327290833478326389025 : Rat) / 5658790169340285549250849)
def q11EdgeS002G029082P05LogP2 : Rat := ((1045053732632291826471448544750087695640450625 : Rat) / 32021906180622257602622733527235913980425127220801)
def q11EdgeS002G029082P05LogP3 : Rat := ((33783755951416197299938387234396810128895034122059400607180054390625 : Rat) / 181205247898442161557039234333260097191715857881562332561169775242959710049)
def q11EdgeS002G029082P05LogP4 : Rat := ((1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625 : Rat) / 1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601)
def q11EdgeS002G029082P05LogP5 : Rat := ((35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625 : Rat) / 5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249)
def q11EdgeS002G029082P05LogP6 : Rat := ((1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625 : Rat) / 32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401)
theorem q11EdgeS002G029082P05LogH6_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 6 0 = q11EdgeS002G029082P05LogH6 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P05LogH5_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 5 1 = q11EdgeS002G029082P05LogH5 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32327290833478326389025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5658790169340285549250849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH6)) = q11EdgeS002G029082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 5 0 q11EdgeS002G029082P05LogH6 q11EdgeS002G029082P05LogH5 q11EdgeS002G029082P05LogH6_exact hBridge32
theorem q11EdgeS002G029082P05LogH4_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 4 2 = q11EdgeS002G029082P05LogH4 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH4 = N3.frac (62537637480244445979260564) (560220226764688269375834051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62246691862743141041759339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32327290833478326389025 : Int) * (1 : Int) * (62246691862743141041759339 : Int) = (32327290833478326389025 : Int) * 5658790169340285549250849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH5) = N3.frac (32327290833478326389025) (62246691862743141041759339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62246691862743141041759339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560220226764688269375834051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62246691862743141041759339 + (32327290833478326389025 : Int) * 9) * (560220226764688269375834051 : Int) = (62537637480244445979260564 : Int) * 9 * 62246691862743141041759339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH5)) = N3.frac (62537637480244445979260564) (560220226764688269375834051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560220226764688269375834051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560220226764688269375834051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62537637480244445979260564 : Int) * 560220226764688269375834051 = (62537637480244445979260564 : Int) * 560220226764688269375834051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH5)) = q11EdgeS002G029082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 4 1 q11EdgeS002G029082P05LogH5 q11EdgeS002G029082P05LogH4 q11EdgeS002G029082P05LogH5_exact hBridge32
theorem q11EdgeS002G029082P05LogH3_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 3 3 = q11EdgeS002G029082P05LogH3 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH3 = N3.frac (353813379849515664550620086016300194716156836581111) (2465686775907913835401950481597165376492734796001677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P05LogH4 = N3.frac (62537637480244445979260564) (560220226764688269375834051) := rfl
  have hInt19 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560220226764688269375834051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352240967986844833628850068799595053784676399428811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32327290833478326389025 : Int) * (62537637480244445979260564 : Int) * (352240967986844833628850068799595053784676399428811 : Int) = (224630266095832988824288173815020133068633878900 : Int) * 5658790169340285549250849 * 560220226764688269375834051 := rfl
  have hBridge23 : ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH4) = N3.frac (224630266095832988824288173815020133068633878900) (352240967986844833628850068799595053784676399428811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352240967986844833628850068799595053784676399428811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2465686775907913835401950481597165376492734796001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352240967986844833628850068799595053784676399428811 + (224630266095832988824288173815020133068633878900 : Int) * 7) * (2465686775907913835401950481597165376492734796001677 : Int) = (353813379849515664550620086016300194716156836581111 : Int) * 7 * 352240967986844833628850068799595053784676399428811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH4)) = N3.frac (353813379849515664550620086016300194716156836581111) (2465686775907913835401950481597165376492734796001677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2465686775907913835401950481597165376492734796001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2465686775907913835401950481597165376492734796001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353813379849515664550620086016300194716156836581111 : Int) * 2465686775907913835401950481597165376492734796001677 = (353813379849515664550620086016300194716156836581111 : Int) * 2465686775907913835401950481597165376492734796001677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH4)) = q11EdgeS002G029082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 3 2 q11EdgeS002G029082P05LogH4 q11EdgeS002G029082P05LogH3 q11EdgeS002G029082P05LogH4_exact hBridge32
theorem q11EdgeS002G029082P05LogH2_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 2 4 = q11EdgeS002G029082P05LogH2 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH2 = N3.frac (2001427604047986086369209658592189700593369110775491238441241008280523029664) (9966288634414318885637157888329305345544372183485928290864337638362784052695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P05LogH3 = N3.frac (353813379849515664550620086016300194716156836581111) (2465686775907913835401950481597165376492734796001677) := rfl
  have hInt19 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2465686775907913835401950481597165376492734796001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1993257726882863777127431577665861069108874436697185658172867527672556810539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32327290833478326389025 : Int) * (353813379849515664550620086016300194716156836581111 : Int) * (1993257726882863777127431577665861069108874436697185658172867527672556810539 : Int) = (1633975433024461848355616185265726296898934815661116053674696121593243825 : Int) * 5658790169340285549250849 * 2465686775907913835401950481597165376492734796001677 := rfl
  have hBridge23 : ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH3) = N3.frac (1633975433024461848355616185265726296898934815661116053674696121593243825) (1993257726882863777127431577665861069108874436697185658172867527672556810539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1993257726882863777127431577665861069108874436697185658172867527672556810539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9966288634414318885637157888329305345544372183485928290864337638362784052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1993257726882863777127431577665861069108874436697185658172867527672556810539 + (1633975433024461848355616185265726296898934815661116053674696121593243825 : Int) * 5) * (9966288634414318885637157888329305345544372183485928290864337638362784052695 : Int) = (2001427604047986086369209658592189700593369110775491238441241008280523029664 : Int) * 5 * 1993257726882863777127431577665861069108874436697185658172867527672556810539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH3)) = N3.frac (2001427604047986086369209658592189700593369110775491238441241008280523029664) (9966288634414318885637157888329305345544372183485928290864337638362784052695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9966288634414318885637157888329305345544372183485928290864337638362784052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9966288634414318885637157888329305345544372183485928290864337638362784052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2001427604047986086369209658592189700593369110775491238441241008280523029664 : Int) * 9966288634414318885637157888329305345544372183485928290864337638362784052695 = (2001427604047986086369209658592189700593369110775491238441241008280523029664 : Int) * 9966288634414318885637157888329305345544372183485928290864337638362784052695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH3)) = q11EdgeS002G029082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 2 3 q11EdgeS002G029082P05LogH3 q11EdgeS002G029082P05LogH2 q11EdgeS002G029082P05LogH3_exact hBridge32
theorem q11EdgeS002G029082P05LogH1_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 1 5 = q11EdgeS002G029082P05LogH1 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH1 = N3.frac (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171) (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P05LogH2 = N3.frac (2001427604047986086369209658592189700593369110775491238441241008280523029664) (9966288634414318885637157888329305345544372183485928290864337638362784052695) := rfl
  have hInt19 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9966288634414318885637157888329305345544372183485928290864337638362784052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11279427229846313356965750938538595777787731009322790894224876880150132819297423124048085804277897611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32327290833478326389025 : Int) * (2001427604047986086369209658592189700593369110775491238441241008280523029664 : Int) * (11279427229846313356965750938538595777787731009322790894224876880150132819297423124048085804277897611 : Int) = (12940146447642189988146825661435755924465318215982104316029912719536950662086597395025906815807520 : Int) * 5658790169340285549250849 * 9966288634414318885637157888329305345544372183485928290864337638362784052695 := rfl
  have hBridge23 : ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH2) = N3.frac (12940146447642189988146825661435755924465318215982104316029912719536950662086597395025906815807520) (11279427229846313356965750938538595777787731009322790894224876880150132819297423124048085804277897611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11279427229846313356965750938538595777787731009322790894224876880150132819297423124048085804277897611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11279427229846313356965750938538595777787731009322790894224876880150132819297423124048085804277897611 + (12940146447642189988146825661435755924465318215982104316029912719536950662086597395025906815807520 : Int) * 3) * (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 : Int) = (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171 : Int) * 3 * 11279427229846313356965750938538595777787731009322790894224876880150132819297423124048085804277897611 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH2)) = N3.frac (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171) (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171 : Int) * 33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 = (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171 : Int) * 33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH2)) = q11EdgeS002G029082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 1 4 q11EdgeS002G029082P05LogH2 q11EdgeS002G029082P05LogH1 q11EdgeS002G029082P05LogH2_exact hBridge32
theorem q11EdgeS002G029082P05LogH0_exact : hsum (q11EdgeS002G029082P05LogY ^ 2) 0 6 = q11EdgeS002G029082P05LogH0 := by
  have hBridge1 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt2 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge6 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge8 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P05LogH0 = N3.frac (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164) (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P05LogH1 = N3.frac (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171) (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833) := rfl
  have hInt19 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32327290833478326389025 : Int) * (11318247669189239926930191415522903045561126963970737207172966618308743671283682916233163524725320171 : Int) * (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) = (121962761375739582989927292887200570279785041529829587704426783203180505899856084964430833246389234090230832048460475174425 : Int) * 5658790169340285549250849 * 33838281689538940070897252815615787333363193027968372682674630640450398457892269372144257412833692833 := rfl
  have hBridge23 : ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH1) = N3.frac (121962761375739582989927292887200570279785041529829587704426783203180505899856084964430833246389234090230832048460475174425) (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 + (121962761375739582989927292887200570279785041529829587704426783203180505899856084964430833246389234090230832048460475174425 : Int) * 1) * (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) = (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164 : Int) * 1 * 63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH1)) = N3.frac (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164) (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164 : Int) * 63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 = (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164 : Int) * 63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P05LogY ^ 2) * q11EdgeS002G029082P05LogH1)) = q11EdgeS002G029082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 0 5 q11EdgeS002G029082P05LogH1 q11EdgeS002G029082P05LogH0 q11EdgeS002G029082P05LogH1_exact hBridge32
theorem q11EdgeS002G029082P05LogP0_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P05LogP0 := by
  have hBridge1 : q11EdgeS002G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P05LogP1_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P05LogP1 := by
  have hBridge1 : q11EdgeS002G029082P05LogP1 = N3.frac (32327290833478326389025) (5658790169340285549250849) := rfl
  have hBridge2 : q11EdgeS002G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt4 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge8 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge10 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32327290833478326389025 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 1 * 5658790169340285549250849 := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogP0 * (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32327290833478326389025 : Int) * 5658790169340285549250849 = (32327290833478326389025 : Int) * 5658790169340285549250849 := rfl
  have hBridge19 : (q11EdgeS002G029082P05LogP0 * (q11EdgeS002G029082P05LogY ^ 2)) = q11EdgeS002G029082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 0 q11EdgeS002G029082P05LogP0 q11EdgeS002G029082P05LogP1 q11EdgeS002G029082P05LogP0_exact hBridge19
theorem q11EdgeS002G029082P05LogP2_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P05LogP2 := by
  have hBridge1 : q11EdgeS002G029082P05LogP2 = N3.frac (1045053732632291826471448544750087695640450625) (32021906180622257602622733527235913980425127220801) := rfl
  have hBridge2 : q11EdgeS002G029082P05LogP1 = N3.frac (32327290833478326389025) (5658790169340285549250849) := rfl
  have hBridge3 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt4 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge8 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge10 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge9.trans hBridge8
  have hInt11 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32021906180622257602622733527235913980425127220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32327290833478326389025 : Int) * (32327290833478326389025 : Int) * (32021906180622257602622733527235913980425127220801 : Int) = (1045053732632291826471448544750087695640450625 : Int) * 5658790169340285549250849 * 5658790169340285549250849 := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogP1 * (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (1045053732632291826471448544750087695640450625) (32021906180622257602622733527235913980425127220801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32021906180622257602622733527235913980425127220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32021906180622257602622733527235913980425127220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1045053732632291826471448544750087695640450625 : Int) * 32021906180622257602622733527235913980425127220801 = (1045053732632291826471448544750087695640450625 : Int) * 32021906180622257602622733527235913980425127220801 := rfl
  have hBridge19 : (q11EdgeS002G029082P05LogP1 * (q11EdgeS002G029082P05LogY ^ 2)) = q11EdgeS002G029082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 1 q11EdgeS002G029082P05LogP1 q11EdgeS002G029082P05LogP2 q11EdgeS002G029082P05LogP1_exact hBridge19
theorem q11EdgeS002G029082P05LogP3_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P05LogP3 := by
  have hBridge1 : q11EdgeS002G029082P05LogP3 = N3.frac (33783755951416197299938387234396810128895034122059400607180054390625) (181205247898442161557039234333260097191715857881562332561169775242959710049) := rfl
  have hBridge2 : q11EdgeS002G029082P05LogP2 = N3.frac (1045053732632291826471448544750087695640450625) (32021906180622257602622733527235913980425127220801) := rfl
  have hBridge3 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt4 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge8 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge10 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge9.trans hBridge8
  have hInt11 : (32021906180622257602622733527235913980425127220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181205247898442161557039234333260097191715857881562332561169775242959710049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1045053732632291826471448544750087695640450625 : Int) * (32327290833478326389025 : Int) * (181205247898442161557039234333260097191715857881562332561169775242959710049 : Int) = (33783755951416197299938387234396810128895034122059400607180054390625 : Int) * 32021906180622257602622733527235913980425127220801 * 5658790169340285549250849 := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogP2 * (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (33783755951416197299938387234396810128895034122059400607180054390625) (181205247898442161557039234333260097191715857881562332561169775242959710049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181205247898442161557039234333260097191715857881562332561169775242959710049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181205247898442161557039234333260097191715857881562332561169775242959710049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33783755951416197299938387234396810128895034122059400607180054390625 : Int) * 181205247898442161557039234333260097191715857881562332561169775242959710049 = (33783755951416197299938387234396810128895034122059400607180054390625 : Int) * 181205247898442161557039234333260097191715857881562332561169775242959710049 := rfl
  have hBridge19 : (q11EdgeS002G029082P05LogP2 * (q11EdgeS002G029082P05LogY ^ 2)) = q11EdgeS002G029082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 2 q11EdgeS002G029082P05LogP2 q11EdgeS002G029082P05LogP3 q11EdgeS002G029082P05LogP2_exact hBridge19
theorem q11EdgeS002G029082P05LogP4_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P05LogP4 := by
  have hBridge1 : q11EdgeS002G029082P05LogP4 = N3.frac (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625) (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601) := rfl
  have hBridge2 : q11EdgeS002G029082P05LogP3 = N3.frac (33783755951416197299938387234396810128895034122059400607180054390625) (181205247898442161557039234333260097191715857881562332561169775242959710049) := rfl
  have hBridge3 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt4 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge8 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge10 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge9.trans hBridge8
  have hInt11 : (181205247898442161557039234333260097191715857881562332561169775242959710049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33783755951416197299938387234396810128895034122059400607180054390625 : Int) * (32327290833478326389025 : Int) * (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 : Int) = (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625 : Int) * 181205247898442161557039234333260097191715857881562332561169775242959710049 * 5658790169340285549250849 := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogP3 * (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625) (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625 : Int) * 1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 = (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625 : Int) * 1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 := rfl
  have hBridge19 : (q11EdgeS002G029082P05LogP3 * (q11EdgeS002G029082P05LogY ^ 2)) = q11EdgeS002G029082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 3 q11EdgeS002G029082P05LogP3 q11EdgeS002G029082P05LogP4 q11EdgeS002G029082P05LogP3_exact hBridge19
theorem q11EdgeS002G029082P05LogP5_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P05LogP5 := by
  have hBridge1 : q11EdgeS002G029082P05LogP5 = N3.frac (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625) (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249) := rfl
  have hBridge2 : q11EdgeS002G029082P05LogP4 = N3.frac (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625) (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601) := rfl
  have hBridge3 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt4 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge8 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge10 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge9.trans hBridge8
  have hInt11 : (1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1092137304088685690333960340096696705985081167456205970814825240471481291545295753062890625 : Int) * (32327290833478326389025 : Int) * (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 : Int) = (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625 : Int) * 1025402475440573941542340994412599616162521000847526444929534261831830256299765738549825982207081601 * 5658790169340285549250849 := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogP4 * (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625) (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625 : Int) * 5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 = (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625 : Int) * 5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 := rfl
  have hBridge19 : (q11EdgeS002G029082P05LogP4 * (q11EdgeS002G029082P05LogY ^ 2)) = q11EdgeS002G029082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 4 q11EdgeS002G029082P05LogP4 q11EdgeS002G029082P05LogP5 q11EdgeS002G029082P05LogP4_exact hBridge19
theorem q11EdgeS002G029082P05LogP6_exact : (q11EdgeS002G029082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P05LogP6 := by
  have hBridge1 : q11EdgeS002G029082P05LogP6 = N3.frac (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625) (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401) := rfl
  have hBridge2 : q11EdgeS002G029082P05LogP5 = N3.frac (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625) (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249) := rfl
  have hBridge3 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hInt4 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge8 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge10 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge9.trans hBridge8
  have hInt11 : (5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35305840259365900429135552205609138352778824514172401189632823883637237648314390736941520353832381181384775390625 : Int) * (32327290833478326389025 : Int) * (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 : Int) = (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625 : Int) * 5802537447640313408675855822562324582364499434862482247646950610749098979411747522794808865650560219878866861094748161529249 * 5658790169340285549250849 := rfl
  have hBridge15 : (q11EdgeS002G029082P05LogP5 * (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625) (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625 : Int) * 32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 = (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625 : Int) * 32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 := rfl
  have hBridge19 : (q11EdgeS002G029082P05LogP5 * (q11EdgeS002G029082P05LogY ^ 2)) = q11EdgeS002G029082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05LogY ^ 2) 5 q11EdgeS002G029082P05LogP5 q11EdgeS002G029082P05LogP6 q11EdgeS002G029082P05LogP5_exact hBridge19
def q11EdgeS002G029082P05LogPositive : QI := ⟨((928649266921 : Rat) / 1099511627776), ((928649266923 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P05LogPositive_exact : logPos q11EdgeS002G029082P05LogArgument q11EdgeS002G029082P05LogK = q11EdgeS002G029082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P05LogArgument q11EdgeS002G029082P05LogK q11EdgeS002G029082P05LogDown q11EdgeS002G029082P05LogUp q11EdgeS002G029082P05LogY q11EdgeS002G029082P05LogH0 q11EdgeS002G029082P05LogP6 q11EdgeS002G029082P05LogPositive
    q11EdgeS002G029082P05LogDown_exact q11EdgeS002G029082P05LogUp_exact q11EdgeS002G029082P05LogY_exact q11EdgeS002G029082P05LogH0_exact q11EdgeS002G029082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P05LogDown = N3.frac (1279309544431) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P05LogUp = N3.frac (79956846527) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G029082P05LogY = N3.frac (179797916655) (2378821172207) := rfl
  have hBridge7 : q11EdgeS002G029082P05LogH0 = N3.frac (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164) (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739) := rfl
  have hBridge8 : q11EdgeS002G029082P05LogP6 = N3.frac (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625) (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1279309544431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279309544430 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2378821172207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378821172206 rfl
  have hInt15 : (0 : Int) * 2378821172207 ≤ (179797916655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179797916655 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G029082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179797916655 : Int) * (63949874685419187078424341341072770976289278825017134311820883501443269279429078835707328355402551652757766304090690251996164 : Int) * (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) = (11498054238786693342064392673165473004284762735350487043943711993080961502113511422485930661617386201036873366846865311489827242251711420 : Int) * 2378821172207 * 63827911924043447495434414048185570406009493783487304724116456718240088773529222750742897522156162418667535472042229776821739 := rfl
  have hBridge21 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0) = N3.frac (11498054238786693342064392673165473004284762735350487043943711993080961502113511422485930661617386201036873366846865311489827242251711420) (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11498054238786693342064392673165473004284762735350487043943711993080961502113511422485930661617386201036873366846865311489827242251711420 : Int) * (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) = (22996108477573386684128785346330946008569525470700974087887423986161923004227022844971861323234772402073746733693730622979654484503422840 : Int) * 1 * 151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) = N3.frac (22996108477573386684128785346330946008569525470700974087887423986161923004227022844971861323234772402073746733693730622979654484503422840) (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (78109406427343166537636446721479471702588157002112947766095114217506628979859677710484989523004205830091794054842816538388007746938730287199249423611290771529007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179797916655 : Int) * (1141342166184849330418340463519267336041574007292347475263563716766760214239670258239653730790672598686983942941724699802333340087890625 : Int) * (78109406427343166537636446721479471702588157002112947766095114217506628979859677710484989523004205830091794054842816538388007746938730287199249423611290771529007 : Int) = (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * 2378821172207 * 32835341865935877407512715755383540676349657141065906377385509328814662386397762646321634745907510965136533300141467777914465239554558657094151582401 := rfl
  have hBridge31 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) = N3.frac (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375) (78109406427343166537636446721479471702588157002112947766095114217506628979859677710484989523004205830091794054842816538388007746938730287199249423611290771529007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2378821172207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (179797916655 : Int) * (179797916655 : Int) * (5658790169340285549250849 : Int) = (32327290833478326389025 : Int) * 2378821172207 * 2378821172207 := rfl
  have hBridge36 : (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) = N3.frac (32327290833478326389025) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G029082P05LogY ^ 2) = (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogY) := pow_two q11EdgeS002G029082P05LogY
  have hBridge38 : (q11EdgeS002G029082P05LogY ^ 2) = N3.frac (32327290833478326389025) (5658790169340285549250849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5658790169340285549250849 - (32327290833478326389025 : Int) * 1) * (5658790169340285549250849 : Int) = (5626462878506807222861824 : Int) * 1 * 5658790169340285549250849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2)) = N3.frac (5626462878506807222861824) (5658790169340285549250849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78109406427343166537636446721479471702588157002112947766095114217506628979859677710484989523004205830091794054842816538388007746938730287199249423611290771529007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5658790169340285549250849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77663186401004663581964601867292843605844845895670161741586241649259568193194433971729835261558702230413629216510756435971462555032897697292536072567137534738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5626462878506807222861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * 5658790169340285549250849 * (77663186401004663581964601867292843605844845895670161741586241649259568193194433971729835261558702230413629216510756435971462555032897697292536072567137534738432 : Int) = (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * 78109406427343166537636446721479471702588157002112947766095114217506628979859677710484989523004205830091794054842816538388007746938730287199249423611290771529007 * (5626462878506807222861824 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))) = N3.frac (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375) (77663186401004663581964601867292843605844845895670161741586241649259568193194433971729835261558702230413629216510756435971462555032897697292536072567137534738432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77663186401004663581964601867292843605844845895670161741586241649259568193194433971729835261558702230413629216510756435971462555032897697292536072567137534738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * (38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 : Int) = (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * 1 * 77663186401004663581964601867292843605844845895670161741586241649259568193194433971729835261558702230413629216510756435971462555032897697292536072567137534738432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2)))) = N3.frac (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375) (38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G029082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G029082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G029082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((79956846527 : Int) * 1099511627776 - (1279309544431 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G029082P05LogUp - q11EdgeS002G029082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1279309544431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1279309544431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1279309544431 : Int) = (1 : Int) * 1099511627776 * (1279309544431 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G029082P05LogUp - q11EdgeS002G029082P05LogDown) / q11EdgeS002G029082P05LogDown) = N3.frac (1) (1279309544431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22996108477573386684128785346330946008569525470700974087887423986161923004227022844971861323234772402073746733693730622979654484503422840 : Int) * 38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 - (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * 151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973) * (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) = (64693375349588917466188793113034797225870427178001774042435303342922881368993620893776349187214898408921304968966485881087798959172057149640174369123560618376955 : Int) * 151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 * 38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) = N3.frac (64693375349588917466188793113034797225870427178001774042435303342922881368993620893776349187214898408921304968966485881087798959172057149640174369123560618376955) (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G029082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((64693375349588917466188793113034797225870427178001774042435303342922881368993620893776349187214898408921304968966485881087798959172057149640174369123560618376955 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376) * (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 : Int) = (172028292717436406680051662490670398925205394135135595224295078148434913104523283049704442583406059605342357544927744553781523901925957882264731430637242905114079875704175190071 : Int) * 427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogK : Rat) * L2.lo)) = N3.frac (172028292717436406680051662490670398925205394135135595224295078148434913104523283049704442583406059605342357544927744553781523901925957882264731430637242905114079875704175190071) (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22996108477573386684128785346330946008569525470700974087887423986161923004227022844971861323234772402073746733693730622979654484503422840 : Int) * 38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 + (205210943670540699234289334943251296472266800978163853576737903305511979074234177285655588504761159150114601406359493097014824855650328968505859375 : Int) * 151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973) * (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) = (64693375349593432106949545008417951591239178706524163912056822947701569602866342157315982339115182831868409714467788402318738868020191475786998676360867747283205 : Int) * 151835188262678186518286751106792986774686432919205949684125718312863268294306526616291832463735198038883387030619250113905129166860207973 * 38831593200502331790982300933646421802922422947835080870793120824629784096597216985864917630779351115206814608255378217985731277516448848646268036283568767369216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) = N3.frac (64693375349593432106949545008417951591239178706524163912056822947701569602866342157315982339115182831868409714467788402318738868020191475786998676360867747283205) (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1279309544431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((64693375349593432106949545008417951591239178706524163912056822947701569602866342157315982339115182831868409714467788402318738868020191475786998676360867747283205 : Int) * 1279309544431 + (1 : Int) * 427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376) * (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) = (64693375349927321216950290413073889998639507759523556552078781278162723646005545246439167099341142236014920450637305193949699625712232079751578680327737994199301 : Int) * 427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 * 1279309544431 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogUp - q11EdgeS002G029082P05LogDown) / q11EdgeS002G029082P05LogDown)) = N3.frac (64693375349927321216950290413073889998639507759523556552078781278162723646005545246439167099341142236014920450637305193949699625712232079751578680327737994199301) (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G029082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((64693375349927321216950290413073889998639507759523556552078781278162723646005545246439167099341142236014920450637305193949699625712232079751578680327737994199301 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376) * (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 : Int) = (172028292717597770163093733272971642908698190981426132652900932463079740072997980487817533831531523669910938923678255806723216076470761544807669355621630452205304044671955902409 : Int) * 427147525205525649700805310270110639832146652426185889578724329070927625062569386844514093938572862267274960690809160397843044052680937335108948399119256441061376 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogUp - q11EdgeS002G029082P05LogDown) / q11EdgeS002G029082P05LogDown)) + ((q11EdgeS002G029082P05LogK : Rat) * L2.hi)) = N3.frac (172028292717597770163093733272971642908698190981426132652900932463079740072997980487817533831531523669910938923678255806723216076470761544807669355621630452205304044671955902409) (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928649266921 : Int) * 203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 ≤ (172028292717436406680051662490670398925205394135135595224295078148434913104523283049704442583406059605342357544927744553781523901925957882264731430637242905114079875704175190071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113006600744598579119257082482453043934819306417817397577639727341074869211618009370087894140010109188172025909009514629917452179684715907498417557422389063981417474439403012096 rfl
  have hInt114 : (172028292717436406680051662490670398925205394135135595224295078148434913104523283049704442583406059605342357544927744553781523901925957882264731430637242905114079875704175190071 : Int) * 1099511627776 < ((928649266921 : Int)+1) * 203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90673211307901978637550869573530804556919324080203675562850007819241419289439323071487201007395926362553415399397868524876784982276332855351842413776292024018582525560596987903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogK : Rat) * L2.lo))) = N3.frac (928649266921) 1099511627776 := root129_rdn_cert (928649266921 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928649266923 : Int)-1) * 203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 < (172028292717597770163093733272971642908698190981426132652900932463079740072997980487817533831531523669910938923678255806723216076470761544807669355621630452205304044671955902409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86747814595290239500299633906360729878868751472072588255396567586236596759382657130161301301798152574543589314727362724801401862635944537555888874919447962258854195410589712383 rfl
  have hInt118 : (172028292717597770163093733272971642908698190981426132652900932463079740072997980487817533831531523669910938923678255806723216076470761544807669355621630452205304044671955902409 : Int) * 1099511627776 ≤ (928649266923 : Int) * 203679812052500557756807952055983848491738630498021073140489735160316288501057332441575095147406035550725441308407383154794237161961048762850259971198681088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116931997457210318256508318149623118612869879025948484885093167574079691741674675311413793845607882976181851993680020429992835299325104225294371096279233125741145804589410287616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogUp - q11EdgeS002G029082P05LogDown) / q11EdgeS002G029082P05LogDown)) + ((q11EdgeS002G029082P05LogK : Rat) * L2.hi))) = N3.frac (928649266923) 1099511627776 := root129_rup_cert (928649266923 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G029082P05LogPositive.lo = N3.frac (928649266921) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G029082P05LogPositive.hi = N3.frac (928649266923) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928649266921 : Int) * 1099511627776 = (928649266921 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogK : Rat) * L2.lo))) = q11EdgeS002G029082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928649266923 : Int) * 1099511627776 = (928649266923 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P05LogY * q11EdgeS002G029082P05LogP6) / ((1 : Rat) - (q11EdgeS002G029082P05LogY ^ 2))))) + ((q11EdgeS002G029082P05LogUp - q11EdgeS002G029082P05LogDown) / q11EdgeS002G029082P05LogDown)) + ((q11EdgeS002G029082P05LogK : Rat) * L2.hi))) = q11EdgeS002G029082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G029082P05LogValue : QI := ⟨((928649266921 : Rat) / 1099511627776), ((928649266923 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P05LogValue_exact : logI q11EdgeS002G029082P05LogArgument = q11EdgeS002G029082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P05LogArgument q11EdgeS002G029082P05LogK q11EdgeS002G029082P05LogPositive q11EdgeS002G029082P05LogValue q11EdgeS002G029082P05LogK_exact q11EdgeS002G029082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P05LogArgument = N3.frac (225081474878507086175886544854706947449) (96723932023762928353251828649506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96723932023762928353251828649506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96723932023762928353251828649506249999 rfl
  have hInt7 : (0 : Int) * 96723932023762928353251828649506250000 < (225081474878507086175886544854706947449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225081474878507086175886544854706947448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P05LogPositive.lo = N3.frac (928649266921) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082P05LogPositive.hi = N3.frac (928649266923) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082P05LogValue.lo = N3.frac (928649266921) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082P05LogValue.hi = N3.frac (928649266923) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (928649266921 : Int) * 1099511627776 = (928649266921 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082P05LogPositive.lo = q11EdgeS002G029082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (928649266923 : Int) * 1099511627776 = (928649266923 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082P05LogPositive.hi = q11EdgeS002G029082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P05AtanMagnitude : Rat := ((14884126506315275893 : Rat) / 1882618660937500000)
def q11EdgeS002G029082P05AtanReduced : Rat := ((1882618660937500000 : Rat) / 14884126506315275893)
def q11EdgeS002G029082P05AtanRatio : Rat := ((-7353651862565275893 : Rat) / 61419124686198603572)
def q11EdgeS002G029082P05AtanDown : Rat := ((-131643454231 : Rat) / 1099511627776)
def q11EdgeS002G029082P05AtanUp : Rat := ((-65821727115 : Rat) / 549755813888)
def q11EdgeS002G029082P05AtanIndex : Nat := 1
theorem q11EdgeS002G029082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P05AtanArgument = q11EdgeS002G029082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P05AtanArgument = N3.frac (14884126506315275893) (1882618660937500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt5 : (0 : Int) * 1882618660937500000 ≤ (14884126506315275893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14884126506315275893 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P05AtanMagnitude = N3.frac (14884126506315275893) (1882618660937500000) := rfl
  have hInt8 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14884126506315275893 : Int) * 1882618660937500000 = (14884126506315275893 : Int) * 1882618660937500000 := rfl
  have hBridge11 : q11EdgeS002G029082P05AtanArgument = q11EdgeS002G029082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P05AtanMagnitude = q11EdgeS002G029082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P05AtanMagnitude = N3.frac (14884126506315275893) (1882618660937500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt5 : (1 : Int) * 1882618660937500000 < (14884126506315275893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13001507845377775892 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1882618660937500000 * (14884126506315275893 : Int) = (1882618660937500000 : Int) * 1 * (14884126506315275893 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P05AtanMagnitude) = N3.frac (1882618660937500000) (14884126506315275893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P05AtanReduced = N3.frac (1882618660937500000) (14884126506315275893) := rfl
  have hInt14 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1882618660937500000 : Int) * 14884126506315275893 = (1882618660937500000 : Int) * 14884126506315275893 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P05AtanMagnitude) = q11EdgeS002G029082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P05AtanIndex_exact : atIdx q11EdgeS002G029082P05AtanReduced = q11EdgeS002G029082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P05AtanReduced = N3.frac (1882618660937500000) (14884126506315275893) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14884126506315275893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14884126506315275892 rfl
  have hInt12 : (1 : Int) * 14884126506315275893 ≤ (1882618660937500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176822781184724107 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G029082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14884126506315275893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14884126506315275892 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1882618660937500000 : Int) * 8 < (3 : Int) * 14884126506315275893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29591430231445827678 rfl
  have hBridge25 : q11EdgeS002G029082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G029082P05AtanIndex]
theorem q11EdgeS002G029082P05AtanRatio_exact : (q11EdgeS002G029082P05AtanReduced - (q11EdgeS002G029082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P05AtanReduced * ((q11EdgeS002G029082P05AtanIndex : Rat) / 4)) = q11EdgeS002G029082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P05AtanReduced = N3.frac (1882618660937500000) (14884126506315275893) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G029082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G029082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59536506025261103572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1882618660937500000 : Int) * 4 - (1 : Int) * 14884126506315275893) * (59536506025261103572 : Int) = (-7353651862565275893 : Int) * 14884126506315275893 * 4 := rfl
  have hBridge16 : (q11EdgeS002G029082P05AtanReduced - ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7353651862565275893) (59536506025261103572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1882618660937500000 : Int) * (1 : Int) * (14884126506315275893 : Int) = (470654665234375000 : Int) * 14884126506315275893 * 4 := rfl
  have hBridge22 : (q11EdgeS002G029082P05AtanReduced * ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (470654665234375000) (14884126506315275893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14884126506315275893 + (470654665234375000 : Int) * 1) * (14884126506315275893 : Int) = (15354781171549650893 : Int) * 1 * 14884126506315275893 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P05AtanReduced * ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15354781171549650893) (14884126506315275893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59536506025261103572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14884126506315275893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61419124686198603572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15354781171549650893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7353651862565275893 : Int) * 14884126506315275893 * (61419124686198603572 : Int) = (-7353651862565275893 : Int) * 59536506025261103572 * (15354781171549650893 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P05AtanReduced - ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P05AtanReduced * ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7353651862565275893) (61419124686198603572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P05AtanRatio = N3.frac (-7353651862565275893) (61419124686198603572) := rfl
  have hInt35 : (61419124686198603572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61419124686198603572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7353651862565275893 : Int) * 61419124686198603572 = (-7353651862565275893 : Int) * 61419124686198603572 := rfl
  have hBridge38 : ((q11EdgeS002G029082P05AtanReduced - ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P05AtanReduced * ((q11EdgeS002G029082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P05AtanDown_exact : rdn q11EdgeS002G029082P05AtanRatio = q11EdgeS002G029082P05AtanDown := by
  have hBridge1 : q11EdgeS002G029082P05AtanRatio = N3.frac (-7353651862565275893) (61419124686198603572) := rfl
  have hInt2 : 0 < (61419124686198603572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-131643454231 : Int) * 61419124686198603572 ≤ (-7353651862565275893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28507370539733109164 rfl
  have hInt4 : (-7353651862565275893 : Int) * 1099511627776 < ((-131643454231 : Int)+1) * 61419124686198603572 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32911754146465494407 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P05AtanRatio) = N3.frac (-131643454231) 1099511627776 := root129_rdn_cert (-131643454231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131643454231 : Int) * 1099511627776 = (-131643454231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P05AtanRatio) = q11EdgeS002G029082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P05AtanUp_exact : rup q11EdgeS002G029082P05AtanRatio = q11EdgeS002G029082P05AtanUp := by
  have hBridge1 : q11EdgeS002G029082P05AtanRatio = N3.frac (-7353651862565275893) (61419124686198603572) := rfl
  have hInt2 : 0 < (61419124686198603572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-131643454230 : Int)-1) * 61419124686198603572 < (-7353651862565275893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28507370539733109163 rfl
  have hInt4 : (-7353651862565275893 : Int) * 1099511627776 ≤ (-131643454230 : Int) * 61419124686198603572 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32911754146465494408 rfl
  have hBridge5 : (rup q11EdgeS002G029082P05AtanRatio) = N3.frac (-131643454230) 1099511627776 := root129_rup_cert (-131643454230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P05AtanUp = N3.frac (-65821727115) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131643454230 : Int) * 549755813888 = (-65821727115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P05AtanRatio) = q11EdgeS002G029082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P05AtanH0 : Rat := ((8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G029082P05AtanH1 : Rat := ((2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G029082P05AtanH2 : Rat := ((1212025888532553439888109236221803799633908109846945095264190879698510771893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G029082P05AtanH3 : Rat := ((143094380200605056782238659545100098795528696524575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G029082P05AtanH4 : Rat := ((13142214024384096395555687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P05AtanP1 : Rat := ((17329999041869391801361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082P05AtanP2 : Rat := ((300328866791194037849434627093875724481452321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082P05AtanP3 : Rat := ((5204698973737112877675923786347062107181302857775222921987624408881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082P05AtanP4 : Rat := ((90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082P05AtanP5 : Rat := ((1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082P05AtanP6 : Rat := ((27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082P05AtanH6_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 6 0 = q11EdgeS002G029082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P05AtanH5_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 5 1 = q11EdgeS002G029082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17329999041869391801361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH6)) = q11EdgeS002G029082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P05AtanDown ^ 2) 5 0 q11EdgeS002G029082P05AtanH6 q11EdgeS002G029082P05AtanH5 q11EdgeS002G029082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc46c71bb02f610d : q11EdgeS002G029082P05AtanH4 = N3.frac (13142214024384096395555687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanH4_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 4 2 = q11EdgeS002G029082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH4 = N3.frac (13142214024384096395555687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc46c71bb02f610d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17329999041869391801361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17329999041869391801361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH5) = N3.frac (-17329999041869391801361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17329999041869391801361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142214024384096395555687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH5)) = N3.frac (13142214024384096395555687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142214024384096395555687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142214024384096395555687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH5)) = q11EdgeS002G029082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P05AtanDown ^ 2) 4 1 q11EdgeS002G029082P05AtanH5 q11EdgeS002G029082P05AtanH4 q11EdgeS002G029082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68c3c229c99bef0e : q11EdgeS002G029082P05AtanH3 = N3.frac (143094380200605056782238659545100098795528696524575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanH3_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 3 3 = q11EdgeS002G029082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH3 = N3.frac (143094380200605056782238659545100098795528696524575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68c3c229c99bef0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P05AtanH4 = N3.frac (13142214024384096395555687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc46c71bb02f610d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17329999041869391801361 : Int) * (13142214024384096395555687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-227754556450618874275162699115988592915517890007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH4) = N3.frac (-227754556450618874275162699115988592915517890007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-227754556450618874275162699115988592915517890007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143094380200605056782238659545100098795528696524575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH4)) = N3.frac (143094380200605056782238659545100098795528696524575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143094380200605056782238659545100098795528696524575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143094380200605056782238659545100098795528696524575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH4)) = q11EdgeS002G029082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P05AtanDown ^ 2) 3 2 q11EdgeS002G029082P05AtanH4 q11EdgeS002G029082P05AtanH3 q11EdgeS002G029082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2c7cf7ebe8a7729 : q11EdgeS002G029082P05AtanH2 = N3.frac (1212025888532553439888109236221803799633908109846945095264190879698510771893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanH2_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 2 4 = q11EdgeS002G029082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH2 = N3.frac (1212025888532553439888109236221803799633908109846945095264190879698510771893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2c7cf7ebe8a7729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P05AtanH3 = N3.frac (143094380200605056782238659545100098795528696524575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68c3c229c99bef0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17329999041869391801361 : Int) * (143094380200605056782238659545100098795528696524575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2479825471773380102623186358607746366907646137571768542816443559454946575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH3) = N3.frac (-2479825471773380102623186358607746366907646137571768542816443559454946575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2479825471773380102623186358607746366907646137571768542816443559454946575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212025888532553439888109236221803799633908109846945095264190879698510771893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH3)) = N3.frac (1212025888532553439888109236221803799633908109846945095264190879698510771893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212025888532553439888109236221803799633908109846945095264190879698510771893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212025888532553439888109236221803799633908109846945095264190879698510771893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH3)) = q11EdgeS002G029082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P05AtanDown ^ 2) 2 3 q11EdgeS002G029082P05AtanH3 q11EdgeS002G029082P05AtanH2 q11EdgeS002G029082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d739a328677c68ae : q11EdgeS002G029082P05AtanH1 = N3.frac (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanH1_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 1 5 = q11EdgeS002G029082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH1 = N3.frac (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d739a328677c68ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P05AtanH2 = N3.frac (1212025888532553439888109236221803799633908109846945095264190879698510771893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2c7cf7ebe8a7729
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17329999041869391801361 : Int) * (1212025888532553439888109236221803799633908109846945095264190879698510771893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21004407486990049381069667439020422630108999569838118841664263845190736705133095279178117837946373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH2) = N3.frac (-21004407486990049381069667439020422630108999569838118841664263845190736705133095279178117837946373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21004407486990049381069667439020422630108999569838118841664263845190736705133095279178117837946373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH2)) = N3.frac (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH2)) = q11EdgeS002G029082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P05AtanDown ^ 2) 1 4 q11EdgeS002G029082P05AtanH2 q11EdgeS002G029082P05AtanH1 q11EdgeS002G029082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c53bd2b5d78780b8 : q11EdgeS002G029082P05AtanH0 = N3.frac (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanH0_exact : hsum (-q11EdgeS002G029082P05AtanDown ^ 2) 0 6 = q11EdgeS002G029082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge8 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (-17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P05AtanH0 = N3.frac (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c53bd2b5d78780b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P05AtanH1 = N3.frac (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d739a328677c68ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17329999041869391801361 : Int) * (2446060619001661095785180403186812269736014723752095830447168793189473046571506739997343092573798907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42390228183653238215156242374755361133787107469970831528009587173970256535632980582620151026634152059643533800587702912427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH1) = N3.frac (-42390228183653238215156242374755361133787107469970831528009587173970256535632980582620151026634152059643533800587702912427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42390228183653238215156242374755361133787107469970831528009587173970256535632980582620151026634152059643533800587702912427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH1)) = N3.frac (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P05AtanDown ^ 2)) * q11EdgeS002G029082P05AtanH1)) = q11EdgeS002G029082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P05AtanDown ^ 2) 0 5 q11EdgeS002G029082P05AtanH1 q11EdgeS002G029082P05AtanH0 q11EdgeS002G029082P05AtanH1_exact hBridge33
theorem q11EdgeS002G029082P05AtanP0_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_093b4573d0bbc783 : q11EdgeS002G029082P05AtanP1 = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanP1_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP1 = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_093b4573d0bbc783
  have hBridge2 : q11EdgeS002G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge10 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17329999041869391801361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05AtanP0 * (q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17329999041869391801361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17329999041869391801361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P05AtanP0 * (q11EdgeS002G029082P05AtanDown ^ 2)) = q11EdgeS002G029082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05AtanDown ^ 2) 0 q11EdgeS002G029082P05AtanP0 q11EdgeS002G029082P05AtanP1 q11EdgeS002G029082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24613e10e4a39e66 : q11EdgeS002G029082P05AtanP2 = N3.frac (300328866791194037849434627093875724481452321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanP2_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP2 = N3.frac (300328866791194037849434627093875724481452321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24613e10e4a39e66
  have hBridge2 : q11EdgeS002G029082P05AtanP1 = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_093b4573d0bbc783
  have hBridge3 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge10 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17329999041869391801361 : Int) * (17329999041869391801361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (300328866791194037849434627093875724481452321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05AtanP1 * (q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (300328866791194037849434627093875724481452321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300328866791194037849434627093875724481452321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (300328866791194037849434627093875724481452321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P05AtanP1 * (q11EdgeS002G029082P05AtanDown ^ 2)) = q11EdgeS002G029082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05AtanDown ^ 2) 1 q11EdgeS002G029082P05AtanP1 q11EdgeS002G029082P05AtanP2 q11EdgeS002G029082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02597214743e02e9 : q11EdgeS002G029082P05AtanP3 = N3.frac (5204698973737112877675923786347062107181302857775222921987624408881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanP3_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP3 = N3.frac (5204698973737112877675923786347062107181302857775222921987624408881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02597214743e02e9
  have hBridge2 : q11EdgeS002G029082P05AtanP2 = N3.frac (300328866791194037849434627093875724481452321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24613e10e4a39e66
  have hBridge3 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge10 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300328866791194037849434627093875724481452321 : Int) * (17329999041869391801361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5204698973737112877675923786347062107181302857775222921987624408881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05AtanP2 * (q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (5204698973737112877675923786347062107181302857775222921987624408881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5204698973737112877675923786347062107181302857775222921987624408881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5204698973737112877675923786347062107181302857775222921987624408881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P05AtanP2 * (q11EdgeS002G029082P05AtanDown ^ 2)) = q11EdgeS002G029082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05AtanDown ^ 2) 2 q11EdgeS002G029082P05AtanP2 q11EdgeS002G029082P05AtanP3 q11EdgeS002G029082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70485aef494d61e0 : q11EdgeS002G029082P05AtanP4 = N3.frac (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanP4_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP4 = N3.frac (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70485aef494d61e0
  have hBridge2 : q11EdgeS002G029082P05AtanP3 = N3.frac (5204698973737112877675923786347062107181302857775222921987624408881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02597214743e02e9
  have hBridge3 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge10 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5204698973737112877675923786347062107181302857775222921987624408881 : Int) * (17329999041869391801361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05AtanP3 * (q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P05AtanP3 * (q11EdgeS002G029082P05AtanDown ^ 2)) = q11EdgeS002G029082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05AtanDown ^ 2) 3 q11EdgeS002G029082P05AtanP3 q11EdgeS002G029082P05AtanP4 q11EdgeS002G029082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5dd5abeb3c6c4dc : q11EdgeS002G029082P05AtanP5 = N3.frac (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanP5_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP5 = N3.frac (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5dd5abeb3c6c4dc
  have hBridge2 : q11EdgeS002G029082P05AtanP4 = N3.frac (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70485aef494d61e0
  have hBridge3 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge10 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90197428228082772972551566120965737034411437761667669977346847060756080642507145396287041 : Int) * (17329999041869391801361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05AtanP4 * (q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P05AtanP4 * (q11EdgeS002G029082P05AtanDown ^ 2)) = q11EdgeS002G029082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05AtanDown ^ 2) 4 q11EdgeS002G029082P05AtanP4 q11EdgeS002G029082P05AtanP5 q11EdgeS002G029082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c44f24575bdc9789 : q11EdgeS002G029082P05AtanP6 = N3.frac (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanP6_exact : (q11EdgeS002G029082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P05AtanP6 = N3.frac (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c44f24575bdc9789
  have hBridge2 : q11EdgeS002G029082P05AtanP5 = N3.frac (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5dd5abeb3c6c4dc
  have hBridge3 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131643454231 : Int) * (-131643454231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17329999041869391801361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P05AtanDown ^ 2) = (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanDown) := pow_two q11EdgeS002G029082P05AtanDown
  have hBridge10 : (q11EdgeS002G029082P05AtanDown ^ 2) = N3.frac (17329999041869391801361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1563121344771757689488281752561402923478576501758439897188163544684317779699211990713725454894119609776010462801 : Int) * (17329999041869391801361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P05AtanP5 * (q11EdgeS002G029082P05AtanDown ^ 2)) = N3.frac (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P05AtanP5 * (q11EdgeS002G029082P05AtanDown ^ 2)) = q11EdgeS002G029082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P05AtanDown ^ 2) 5 q11EdgeS002G029082P05AtanP5 q11EdgeS002G029082P05AtanP6 q11EdgeS002G029082P05AtanP5_exact hBridge19
def q11EdgeS002G029082P05AtanSeries : QI := ⟨((-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879 : Rat) / (45045 * 2 ^ 520)), ((-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P05AtanShifted : QI := ⟨((1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G029082P05AtanPositive : QI := ⟨((21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G029082P05AtanValue : QI := ⟨((1588771709299 : Rat) / 1099511627776), ((794385854651 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d6c9c526bbdfc05e : q11EdgeS002G029082P05AtanSeries.lo = N3.frac (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00d6433d9c79a8aa : q11EdgeS002G029082P05AtanSeries.hi = N3.frac (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanSeries_exact : atser q11EdgeS002G029082P05AtanRatio = q11EdgeS002G029082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P05AtanRatio q11EdgeS002G029082P05AtanDown q11EdgeS002G029082P05AtanUp q11EdgeS002G029082P05AtanH0 q11EdgeS002G029082P05AtanP6 q11EdgeS002G029082P05AtanSeries
    q11EdgeS002G029082P05AtanDown_exact q11EdgeS002G029082P05AtanUp_exact q11EdgeS002G029082P05AtanH0_exact q11EdgeS002G029082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P05AtanDown = N3.frac (-131643454231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P05AtanUp = N3.frac (-65821727115) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082P05AtanH0 = N3.frac (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c53bd2b5d78780b8
  have hBridge7 : q11EdgeS002G029082P05AtanP6 = N3.frac (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c44f24575bdc9789
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-131643454231 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131643454230 rfl
  have hBridge11 : q11EdgeS002G029082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-131643454231 : Int) * (8905105599387485024942603688615680783418643464683288640430225083239373753752721758809100998089043433865760957084982361635413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1172298861395188206515229542084250148960878414655141773047038551894450663969249091347463708308191407748678377952003630701393781574282403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanH0) = N3.frac (-1172298861395188206515229542084250148960878414655141773047038551894450663969249091347463708308191407748678377952003630701393781574282403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G029082P05AtanDown) = N3.frac (131643454231) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-131643454231) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (131643454231 : Int) * (27088891407220156004393245709689332524658391322923269497082828672231856912807163118104620908211198171255153346216656295819544671672161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) = N3.frac (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) / (13 : Rat)) = N3.frac (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1172298861395188206515229542084250148960878414655141773047038551894450663969249091347463708308191407748678377952003630701393781574282403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanH0) - (((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) / (13 : Rat))) = N3.frac (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1172298861395188206515229542084250148960878414655141773047038551894450663969249091347463708308191407748678377952003630701393781574282403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3566075236134915789905022076509024759438806617029336969164101744328968956121270735667156909999706518539298679355558890088578225620534048840363191 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18423890703978811619122224012536411041183736781850758041702750292946272549143439315629366092137037488313945424682355210930757842602623715356070475763900580415249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanH0) + (((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) / (13 : Rat))) = N3.frac (-18423890703978811619122224012536411041183736781850758041702750292946272549143439315629366092137037488313945424682355210930757842602623715356070475763900580415249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-65821727115 : Int) * 1099511627776 - (-131643454231 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G029082P05AtanUp - q11EdgeS002G029082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18423890703978811619122224012536411041183736781850758041702750292946272549143439315629366092137037488313945424682355210930757842602623715356070475763900580415249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanH0) + (((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P05AtanUp - q11EdgeS002G029082P05AtanDown)) = N3.frac (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G029082P05AtanSeries.lo = N3.frac (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6c9c526bbdfc05e
  have hBridge53 : q11EdgeS002G029082P05AtanSeries.hi = N3.frac (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00d6433d9c79a8aa
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanH0) - (((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) / (13 : Rat))) = q11EdgeS002G029082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G029082P05AtanDown * q11EdgeS002G029082P05AtanH0) + (((-q11EdgeS002G029082P05AtanDown) * q11EdgeS002G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P05AtanUp - q11EdgeS002G029082P05AtanDown)) = q11EdgeS002G029082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d697d20b4bae55ba : q11EdgeS002G029082P05AtanShifted.lo = N3.frac (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fff79662ea59691 : q11EdgeS002G029082P05AtanShifted.hi = N3.frac (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanShifted_exact : atanS q11EdgeS002G029082P05AtanReduced = q11EdgeS002G029082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P05AtanReduced q11EdgeS002G029082P05AtanRatio q11EdgeS002G029082P05AtanIndex q11EdgeS002G029082P05AtanSeries q11EdgeS002G029082P05AtanShifted
    q11EdgeS002G029082P05AtanIndex_exact q11EdgeS002G029082P05AtanRatio_exact q11EdgeS002G029082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G029082P05AtanSeries.lo = N3.frac (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6c9c526bbdfc05e
  have hBridge9 : q11EdgeS002G029082P05AtanSeries.hi = N3.frac (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00d6433d9c79a8aa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18423890704003524520508638978960452844173944323433668971558763598142579774231639070495286498335210885700243390855832550778691865710937562459620776722364297328879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G029082P05AtanSeries.lo) = N3.frac (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18423890703838192455673240142473826993967703605608312438366406667455821823897114445654229749778718299901450428841460806818394081274298261291596934952278739437329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G029082P05AtanSeries.hi) = N3.frac (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G029082P05AtanShifted.lo = N3.frac (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d697d20b4bae55ba
  have hBridge21 : q11EdgeS002G029082P05AtanShifted.hi = N3.frac (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fff79662ea59691
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G029082P05AtanSeries.lo) = q11EdgeS002G029082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G029082P05AtanSeries.hi) = q11EdgeS002G029082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G029082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ec2b2141afba66ec : q11EdgeS002G029082P05AtanPositive.lo = N3.frac (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c427fa9ae9edf388 : q11EdgeS002G029082P05AtanPositive.hi = N3.frac (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P05AtanPositive_exact : atanP q11EdgeS002G029082P05AtanMagnitude = q11EdgeS002G029082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P05AtanMagnitude q11EdgeS002G029082P05AtanReduced q11EdgeS002G029082P05AtanShifted q11EdgeS002G029082P05AtanPositive
    q11EdgeS002G029082P05AtanReduced_exact q11EdgeS002G029082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P05AtanMagnitude = N3.frac (14884126506315275893) (1882618660937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt7 : (1 : Int) * 1882618660937500000 < (14884126506315275893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13001507845377775892 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P05AtanShifted.lo = N3.frac (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d697d20b4bae55ba
  have hBridge24 : q11EdgeS002G029082P05AtanShifted.hi = N3.frac (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fff79662ea59691
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1855168309159864738879734995748736117183851248562984273342970887021800986856545493067076170177205430473722309030572245650274435134397978429681445893541954445160688286639566783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P05AtanShifted.hi) = N3.frac (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1855168309144097444459051740830903822260297739869291313494160820438004186004657005121512897581548081586597898303265215507561832825812949169207622182191246998863290949262659649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P05AtanShifted.lo) = N3.frac (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P05AtanPositive.lo = N3.frac (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec2b2141afba66ec
  have hBridge46 : q11EdgeS002G029082P05AtanPositive.hi = N3.frac (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c427fa9ae9edf388
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P05AtanShifted.hi) = q11EdgeS002G029082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P05AtanShifted.lo) = q11EdgeS002G029082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P05AtanValue_exact : atanI q11EdgeS002G029082P05AtanArgument = q11EdgeS002G029082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P05AtanArgument q11EdgeS002G029082P05AtanMagnitude q11EdgeS002G029082P05AtanPositive q11EdgeS002G029082P05AtanValue
    q11EdgeS002G029082P05AtanMagnitude_exact q11EdgeS002G029082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P05AtanArgument = N3.frac (14884126506315275893) (1882618660937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt7 : (0 : Int) * 1882618660937500000 ≤ (14884126506315275893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14884126506315275893 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P05AtanPositive.lo = N3.frac (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec2b2141afba66ec
  have hBridge10 : q11EdgeS002G029082P05AtanPositive.hi = N3.frac (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c427fa9ae9edf388
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1588771709299 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13445846014730141962051157607916252029050281819111009801487321291460072153814932988218923932356411577661588800764854975619775552333584801851751507534313488072957197164899991552 rfl
  have hInt13 : (21306204669300632191093233632116662339745581565368942284544811439650816167328156159541529777522681921012954516967280848759954780325334116977422326085072989698324231445506445377 : Int) * 1099511627776 < ((1588771709299 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1299141978538029091423255381443668352109582277289975542740164676128962532089923544252766198525623698224580267887739364241243579777355951156966844992030703927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P05AtanPositive.lo) = N3.frac (1588771709299) 1099511627776 := root129_rdn_cert (1588771709299 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1588771709302 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1292193663364117141993387775454713924255088427539808956801647262572631553986937380667236461619719034715304892729172212153777757929833239528293006165795981213317128443444330495 rfl
  have hInt17 : (21306204669316399485587641827000835489936507139009434846299420826716617894901182077325038223547863552562437378348998055282098227977182117937201245456978400909665220545515073471 : Int) * 1099511627776 ≤ (1588771709302 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13452794329904053911481025213905206456904775668861176387425838705016403131917919151804453669262316241170864175923422127707241374181107513480425346360548210786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G029082P05AtanPositive.hi) = N3.frac (1588771709302) 1099511627776 := root129_rup_cert (1588771709302 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P05AtanValue.lo = N3.frac (1588771709299) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082P05AtanValue.hi = N3.frac (794385854651) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1588771709299 : Int) * 1099511627776 = (1588771709299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P05AtanPositive.lo) = q11EdgeS002G029082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1588771709302 : Int) * 549755813888 = (794385854651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P05AtanPositive.hi) = q11EdgeS002G029082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P05 : EV := ⟨⟨((-657169530155 : Rat) / 1099511627776), ((-82146191269 : Rat) / 137438953472)⟩, ⟨((928649266921 : Rat) / 2199023255552), ((928649266923 : Rat) / 2199023255552)⟩, ⟨((1588771709299 : Rat) / 1099511627776), ((794385854651 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G029082P05AtU_exact : edge q11EdgeS002G029082P05U q11EdgeS002G029082Y = q11EdgeS002G029082P05 := by
  refine q11Edge082_exact q11EdgeS002G029082P05U q11EdgeS002G029082Y q11EdgeS002G029082P05LogArgument q11EdgeS002G029082P05AtanArgument q11EdgeS002G029082P05LogValue q11EdgeS002G029082P05AtanValue q11EdgeS002G029082P05
    q11EdgeS002G029082P05LogArgument_exact q11EdgeS002G029082P05AtanArgument_exact q11EdgeS002G029082P05LogValue_exact q11EdgeS002G029082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P05U = N3.frac (14884126506315275893) (9834832587480222500) := rfl
  have hBridge5 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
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
  have hInt17 : 0 < (9834832587480222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9834832587480222499 rfl
  have hInt18 : (0 : Int) * 9834832587480222500 ≤ (14884126506315275893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14884126506315275893 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P05LogValue.lo = N3.frac (928649266921) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082P05LogValue.hi = N3.frac (928649266923) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (928649266921 : Int) * (2199023255552 : Int) = (928649266921 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) = N3.frac (928649266921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (928649266923 : Int) * (2199023255552 : Int) = (928649266923 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) = N3.frac (928649266923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P05AtanValue.lo = N3.frac (1588771709299) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082P05AtanValue.hi = N3.frac (794385854651) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((928649266921 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1270373988631 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1270373988631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14884126506315275893 : Int) * (-1270373988631 : Int) * (21627025574329658718363320320000 : Int) = (-18908407157116128046995610372483 : Int) * 9834832587480222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) - (1 : Rat))) = N3.frac (-18908407157116128046995610372483) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1588771709299 : Int) * (540675639358241467959083008 : Int) = (149552563394793319840390625 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.lo) = N3.frac (149552563394793319840390625) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18908407157116128046995610372483 : Int) * 540675639358241467959083008 + (149552563394793319840390625 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (-12926304621324395253379985372483 : Int) * 21627025574329658718363320320000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.lo)) = N3.frac (-12926304621324395253379985372483) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((928649266923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1270373988629 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1270373988629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14884126506315275893 : Int) * (-1270373988629 : Int) * (21627025574329658718363320320000 : Int) = (-18908407157086359793982979820697 : Int) * 9834832587480222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) - (1 : Rat))) = N3.frac (-18908407157086359793982979820697) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (794385854651 : Int) * (270337819679120733979541504 : Int) = (74776281697537856319765625 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.hi) = N3.frac (74776281697537856319765625) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18908407157086359793982979820697 : Int) * 270337819679120733979541504 + (74776281697537856319765625 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (-12926304621283331288401729820697 : Int) * 21627025574329658718363320320000 * 270337819679120733979541504 := rfl
  have hBridge77 : ((q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.hi)) = N3.frac (-12926304621283331288401729820697) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-657169530155 : Int) * 21627025574329658718363320320000 ≤ (-12926304621324395253379985372483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11573743045687002522311240712192 rfl
  have hInt80 : (-12926304621324395253379985372483 : Int) * 1099511627776 < ((-657169530155 : Int)+1) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10053282528642656196052079607807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.lo))) = N3.frac (-657169530155) 1099511627776 := root129_rdn_cert (-657169530155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-657169530152 : Int)-1) * 21627025574329658718363320320000 < (-12926304621283331288401729820697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13469998873206103274718524080127 rfl
  have hInt84 : (-12926304621283331288401729820697 : Int) * 1099511627776 ≤ (-657169530152 : Int) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8157026701123555443644796239872 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.hi))) = N3.frac (-657169530152) 1099511627776 := root129_rup_cert (-657169530152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P05.g.lo = N3.frac (-657169530155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-657169530155 : Int) * 1099511627776 = (-657169530155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.lo))) = q11EdgeS002G029082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P05.g.hi = N3.frac (-82146191269) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-657169530152 : Int) * 137438953472 = (-82146191269 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P05AtanValue.hi))) = q11EdgeS002G029082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P05.l.lo = N3.frac (928649266921) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (928649266921 : Int) * 2199023255552 = (928649266921 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.lo) = q11EdgeS002G029082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P05.l.hi = N3.frac (928649266923) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (928649266923 : Int) * 2199023255552 = (928649266923 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P05LogValue.hi) = q11EdgeS002G029082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P05.a.lo = N3.frac (1588771709299) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1588771709299 : Int) * 1099511627776 = (1588771709299 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082P05AtanValue.lo = q11EdgeS002G029082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P05.a.hi = N3.frac (794385854651) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (794385854651 : Int) * 549755813888 = (794385854651 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G029082P05AtanValue.hi = q11EdgeS002G029082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P05_exact : edge (q11EdgeS002G029082X - pinnedEdge 5) q11EdgeS002G029082Y = q11EdgeS002G029082P05 := by
  rw [q11EdgeS002G029082P05U_exact]
  exact q11EdgeS002G029082P05AtU_exact

end Li2Lean.P0.Q11Data
end
