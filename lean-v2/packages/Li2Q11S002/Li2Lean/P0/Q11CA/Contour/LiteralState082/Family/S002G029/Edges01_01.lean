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
def q11EdgeS002G029082P01U : Rat := ((19801542800055387143 : Rat) / 9834832587480222500)
def q11EdgeS002G029082P01LogArgument : Rat := ((395645350284935447353750414785609702449 : Rat) / 96723932023762928353251828649506250000)
def q11EdgeS002G029082P01AtanArgument : Rat := ((19801542800055387143 : Rat) / 1882618660937500000)
theorem q11EdgeS002G029082P01U_exact : q11EdgeS002G029082X - pinnedEdge 1 = q11EdgeS002G029082P01U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (12 : Int) * 19669665174960445000) * (9834832587480222500 : Int) = (19801542800055387143 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 1) = N3.frac (19801542800055387143) (9834832587480222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P01U = N3.frac (19801542800055387143) (9834832587480222500) := rfl
  have hInt9 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19801542800055387143 : Int) * 9834832587480222500 = (19801542800055387143 : Int) * 9834832587480222500 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 1) = q11EdgeS002G029082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P01LogArgument_exact : q11EdgeS002G029082P01U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P01LogArgument := by
  have hBridge1 : q11EdgeS002G029082P01U = N3.frac (19801542800055387143) (9834832587480222500) := rfl
  have hInt2 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19801542800055387143 : Int) * (19801542800055387143 : Int) * (96723932023762928353251828649506250000 : Int) = (392101097262425341765371508535609702449 : Int) * 9834832587480222500 * 9834832587480222500 := rfl
  have hBridge6 : (q11EdgeS002G029082P01U * q11EdgeS002G029082P01U) = N3.frac (392101097262425341765371508535609702449) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01U ^ 2) = (q11EdgeS002G029082P01U * q11EdgeS002G029082P01U) := pow_two q11EdgeS002G029082P01U
  have hBridge8 : (q11EdgeS002G029082P01U ^ 2) = N3.frac (392101097262425341765371508535609702449) (96723932023762928353251828649506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((392101097262425341765371508535609702449 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 96723932023762928353251828649506250000) * (96723932023762928353251828649506250000 : Int) = (395645350284935447353750414785609702449 : Int) * 96723932023762928353251828649506250000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P01U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (395645350284935447353750414785609702449) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P01LogArgument = N3.frac (395645350284935447353750414785609702449) (96723932023762928353251828649506250000) := rfl
  have hInt23 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (395645350284935447353750414785609702449 : Int) * 96723932023762928353251828649506250000 = (395645350284935447353750414785609702449 : Int) * 96723932023762928353251828649506250000 := rfl
  have hBridge26 : ((q11EdgeS002G029082P01U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P01AtanArgument_exact : q11EdgeS002G029082P01U / q11EdgeS002G029082Y = q11EdgeS002G029082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P01U = N3.frac (19801542800055387143) (9834832587480222500) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19801542800055387143 : Int) * 3933933034992089 * (1882618660937500000 : Int) = (19801542800055387143 : Int) * 9834832587480222500 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P01U / q11EdgeS002G029082Y) = N3.frac (19801542800055387143) (1882618660937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P01AtanArgument = N3.frac (19801542800055387143) (1882618660937500000) := rfl
  have hInt10 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19801542800055387143 : Int) * 1882618660937500000 = (19801542800055387143 : Int) * 1882618660937500000 := rfl
  have hBridge13 : (q11EdgeS002G029082P01U / q11EdgeS002G029082Y) = q11EdgeS002G029082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P01LogK : Int := 2
def q11EdgeS002G029082P01LogDown : Rat := ((70273563315 : Rat) / 68719476736)
def q11EdgeS002G029082P01LogUp : Rat := ((1124377013041 : Rat) / 1099511627776)
def q11EdgeS002G029082P01LogY : Rat := ((1554086579 : Rat) / 138993040051)
theorem q11EdgeS002G029082P01LogK_exact : logRed q11EdgeS002G029082P01LogArgument = q11EdgeS002G029082P01LogK := by
  have hBridge1 : q11EdgeS002G029082P01LogArgument = N3.frac (395645350284935447353750414785609702449) (96723932023762928353251828649506250000) := rfl
  have hInt2 : (96723932023762928353251828649506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-25158959737429179701575551782245579951 : Int) * 395645350284935447353750414785609702449 + (102911712022566159856687883974750130328 : Int) * 96723932023762928353251828649506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P01LogArgument.num = (395645350284935447353750414785609702449 : Int) ∧ q11EdgeS002G029082P01LogArgument.den = (96723932023762928353251828649506250000 : Nat) := N3.canonical hInt2 (-25158959737429179701575551782245579951) (102911712022566159856687883974750130328) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 395645350284935447353750414785609702449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (395645350284935447353750414785609702449 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 395645350284935447353750414785609702449 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96723932023762928353251828649506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96723932023762928353251828649506250000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96723932023762928353251828649506250000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395645350284935447353750414785609702449 : Int) * 1 * (386895728095051713413007314598025000000 : Int) = (395645350284935447353750414785609702449 : Int) * 96723932023762928353251828649506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P01LogArgument / pow2z (2 : Int)) = N3.frac (395645350284935447353750414785609702449) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (395645350284935447353750414785609702449 : Int) * 3 ≤ (4 : Int) * 386895728095051713413007314598025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360646861525400511590778014035270892653 rfl
  have hBridge42 : (q11EdgeS002G029082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt45 : (2 : Int) * 386895728095051713413007314598025000000 ≤ (395645350284935447353750414785609702449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413144594664702915235236615160779107347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 395645350284935447353750414785609702449 : Int) - (Nat.log2 96723932023762928353251828649506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G029082P01LogDown_exact : rdn (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK) = q11EdgeS002G029082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogArgument = N3.frac (395645350284935447353750414785609702449) (96723932023762928353251828649506250000) := rfl
  have hInt10 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395645350284935447353750414785609702449 : Int) * 1 * (386895728095051713413007314598025000000 : Int) = (395645350284935447353750414785609702449 : Int) * 96723932023762928353251828649506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK) = N3.frac (395645350284935447353750414785609702449) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (386895728095051713413007314598025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124377013040 : Int) * 386895728095051713413007314598025000000 ≤ (395645350284935447353750414785609702449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344824399353601987961964217073003623424 rfl
  have hInt18 : (395645350284935447353750414785609702449 : Int) * 1099511627776 < ((1124377013040 : Int)+1) * 386895728095051713413007314598025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42071328741449725451043097525021376575 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK)) = N3.frac (1124377013040) 1099511627776 := root129_rdn_cert (1124377013040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P01LogDown = N3.frac (70273563315) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124377013040 : Int) * 68719476736 = (70273563315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK)) = q11EdgeS002G029082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P01LogUp_exact : rup (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK) = q11EdgeS002G029082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogArgument = N3.frac (395645350284935447353750414785609702449) (96723932023762928353251828649506250000) := rfl
  have hInt10 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395645350284935447353750414785609702449 : Int) * 1 * (386895728095051713413007314598025000000 : Int) = (395645350284935447353750414785609702449 : Int) * 96723932023762928353251828649506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK) = N3.frac (395645350284935447353750414785609702449) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (386895728095051713413007314598025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124377013041 : Int)-1) * 386895728095051713413007314598025000000 < (395645350284935447353750414785609702449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344824399353601987961964217073003623423 rfl
  have hInt18 : (395645350284935447353750414785609702449 : Int) * 1099511627776 ≤ (1124377013041 : Int) * 386895728095051713413007314598025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42071328741449725451043097525021376576 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK)) = N3.frac (1124377013041) 1099511627776 := root129_rup_cert (1124377013041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P01LogUp = N3.frac (1124377013041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124377013041 : Int) * 1099511627776 = (1124377013041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P01LogArgument / pow2z q11EdgeS002G029082P01LogK)) = q11EdgeS002G029082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P01LogY_exact : logCoordinate q11EdgeS002G029082P01LogDown = q11EdgeS002G029082P01LogY := by
  have hBridge1 : q11EdgeS002G029082P01LogDown = N3.frac (70273563315) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70273563315 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (1554086579 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P01LogDown - (1 : Rat)) = N3.frac (1554086579) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70273563315 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (138993040051 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P01LogDown + (1 : Rat)) = N3.frac (138993040051) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1554086579 : Int) * 68719476736 * (138993040051 : Int) = (1554086579 : Int) * 68719476736 * (138993040051 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P01LogDown - (1 : Rat)) / (q11EdgeS002G029082P01LogDown + (1 : Rat))) = N3.frac (1554086579) (138993040051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P01LogDown = ((q11EdgeS002G029082P01LogDown - (1 : Rat)) / (q11EdgeS002G029082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P01LogDown = N3.frac (1554086579) (138993040051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt23 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1554086579 : Int) * 138993040051 = (1554086579 : Int) * 138993040051 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P01LogDown = q11EdgeS002G029082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P01LogH0 : Rat := ((9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548 : Rat) / 9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465)
def q11EdgeS002G029082P01LogH1 : Rat := ((160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963 : Rat) / 482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465)
def q11EdgeS002G029082P01LogH2 : Rat := ((4997241537334660109082188199259275579754260946543277875481645392110688 : Rat) / 24983976478617277572548291507376905809748715061414352173835661838830465)
def q11EdgeS002G029082P01LogH3 : Rat := ((36952994793091445078953801353641456569407569759 : Rat) / 258645811714482272030116683453856369713827164293)
def q11EdgeS002G029082P01LogH4 : Rat := ((212531453674663042217780 : Rat) / 1912587453079270118177499)
def q11EdgeS002G029082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P01LogP1 : Rat := ((2415185095027923241 : Rat) / 19319065182618890082601)
def q11EdgeS002G029082P01LogP2 : Rat := ((5833119043245038615935365497387944081 : Rat) / 373226279530277448816907191131105872602925201)
def q11EdgeS002G029082P01LogP3 : Rat := ((14088062170768957286732744867995693628331321128068286521 : Rat) / 7210382822111768419205856134885109901803380970105152142521114527801)
def q11EdgeS002G029082P01LogP4 : Rat := ((34025277772667914682825931403257086312872833450315171655416047123982934561 : Rat) / 139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401)
def q11EdgeS002G029082P01LogP5 : Rat := ((82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201 : Rat) / 2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001)
def q11EdgeS002G029082P01LogP6 : Rat := ((198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441 : Rat) / 51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601)
theorem q11EdgeS002G029082P01LogH6_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 6 0 = q11EdgeS002G029082P01LogH6 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P01LogH5_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 5 1 = q11EdgeS002G029082P01LogH5 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2415185095027923241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19319065182618890082601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH6)) = q11EdgeS002G029082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 5 0 q11EdgeS002G029082P01LogH6 q11EdgeS002G029082P01LogH5 q11EdgeS002G029082P01LogH6_exact hBridge32
theorem q11EdgeS002G029082P01LogH4_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 4 2 = q11EdgeS002G029082P01LogH4 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH4 = N3.frac (212531453674663042217780) (1912587453079270118177499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212509717008807790908611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2415185095027923241 : Int) * (1 : Int) * (212509717008807790908611 : Int) = (2415185095027923241 : Int) * 19319065182618890082601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH5) = N3.frac (2415185095027923241) (212509717008807790908611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212509717008807790908611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1912587453079270118177499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212509717008807790908611 + (2415185095027923241 : Int) * 9) * (1912587453079270118177499 : Int) = (212531453674663042217780 : Int) * 9 * 212509717008807790908611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH5)) = N3.frac (212531453674663042217780) (1912587453079270118177499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1912587453079270118177499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1912587453079270118177499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212531453674663042217780 : Int) * 1912587453079270118177499 = (212531453674663042217780 : Int) * 1912587453079270118177499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH5)) = q11EdgeS002G029082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 4 1 q11EdgeS002G029082P01LogH5 q11EdgeS002G029082P01LogH4 q11EdgeS002G029082P01LogH5_exact hBridge32
theorem q11EdgeS002G029082P01LogH3_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 3 3 = q11EdgeS002G029082P01LogH3 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH3 = N3.frac (36952994793091445078953801353641456569407569759) (258645811714482272030116683453856369713827164293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P01LogH4 = N3.frac (212531453674663042217780) (1912587453079270118177499) := rfl
  have hInt19 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1912587453079270118177499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36949401673497467432873811921979481387689594899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2415185095027923241 : Int) * (212531453674663042217780 : Int) * (36949401673497467432873811921979481387689594899 : Int) = (513302799139663725712775951710740245424980 : Int) * 19319065182618890082601 * 1912587453079270118177499 := rfl
  have hBridge23 : ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH4) = N3.frac (513302799139663725712775951710740245424980) (36949401673497467432873811921979481387689594899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36949401673497467432873811921979481387689594899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258645811714482272030116683453856369713827164293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36949401673497467432873811921979481387689594899 + (513302799139663725712775951710740245424980 : Int) * 7) * (258645811714482272030116683453856369713827164293 : Int) = (36952994793091445078953801353641456569407569759 : Int) * 7 * 36949401673497467432873811921979481387689594899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH4)) = N3.frac (36952994793091445078953801353641456569407569759) (258645811714482272030116683453856369713827164293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258645811714482272030116683453856369713827164293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258645811714482272030116683453856369713827164293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36952994793091445078953801353641456569407569759 : Int) * 258645811714482272030116683453856369713827164293 = (36952994793091445078953801353641456569407569759 : Int) * 258645811714482272030116683453856369713827164293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH4)) = q11EdgeS002G029082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 3 2 q11EdgeS002G029082P01LogH4 q11EdgeS002G029082P01LogH3 q11EdgeS002G029082P01LogH4_exact hBridge32
theorem q11EdgeS002G029082P01LogH2_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 2 4 = q11EdgeS002G029082P01LogH2 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH2 = N3.frac (4997241537334660109082188199259275579754260946543277875481645392110688) (24983976478617277572548291507376905809748715061414352173835661838830465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P01LogH3 = N3.frac (36952994793091445078953801353641456569407569759) (258645811714482272030116683453856369713827164293) := rfl
  have hInt19 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258645811714482272030116683453856369713827164293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4996795295723455514509658301475381161949743012282870434767132367766093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2415185095027923241 : Int) * (36952994793091445078953801353641456569407569759 : Int) * (4996795295723455514509658301475381161949743012282870434767132367766093 : Int) = (89248322240918914505979556778883560903586852081488142902604868919 : Int) * 19319065182618890082601 * 258645811714482272030116683453856369713827164293 := rfl
  have hBridge23 : ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH3) = N3.frac (89248322240918914505979556778883560903586852081488142902604868919) (4996795295723455514509658301475381161949743012282870434767132367766093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4996795295723455514509658301475381161949743012282870434767132367766093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24983976478617277572548291507376905809748715061414352173835661838830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4996795295723455514509658301475381161949743012282870434767132367766093 + (89248322240918914505979556778883560903586852081488142902604868919 : Int) * 5) * (24983976478617277572548291507376905809748715061414352173835661838830465 : Int) = (4997241537334660109082188199259275579754260946543277875481645392110688 : Int) * 5 * 4996795295723455514509658301475381161949743012282870434767132367766093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH3)) = N3.frac (4997241537334660109082188199259275579754260946543277875481645392110688) (24983976478617277572548291507376905809748715061414352173835661838830465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24983976478617277572548291507376905809748715061414352173835661838830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24983976478617277572548291507376905809748715061414352173835661838830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4997241537334660109082188199259275579754260946543277875481645392110688 : Int) * 24983976478617277572548291507376905809748715061414352173835661838830465 = (4997241537334660109082188199259275579754260946543277875481645392110688 : Int) * 24983976478617277572548291507376905809748715061414352173835661838830465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH3)) = q11EdgeS002G029082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 2 3 q11EdgeS002G029082P01LogH3 q11EdgeS002G029082P01LogH2 q11EdgeS002G029082P01LogH3_exact hBridge32
theorem q11EdgeS002G029082P01LogH1_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 1 5 = q11EdgeS002G029082P01LogH1 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH1 = N3.frac (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963) (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P01LogH2 = N3.frac (4997241537334660109082188199259275579754260946543277875481645392110688) (24983976478617277572548291507376905809748715061414352173835661838830465) := rfl
  have hInt19 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24983976478617277572548291507376905809748715061414352173835661838830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2415185095027923241 : Int) * (4997241537334660109082188199259275579754260946543277875481645392110688 : Int) * (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) = (12069263277225096302128581280714880650615247574330809446493751962148206223155806239699808 : Int) * 19319065182618890082601 * 24983976478617277572548291507376905809748715061414352173835661838830465 := rfl
  have hBridge23 : ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH2) = N3.frac (12069263277225096302128581280714880650615247574330809446493751962148206223155806239699808) (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 + (12069263277225096302128581280714880650615247574330809446493751962148206223155806239699808 : Int) * 3) * (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) = (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963 : Int) * 3 * 482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH2)) = N3.frac (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963) (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963 : Int) * 482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 = (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963 : Int) * 482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH2)) = q11EdgeS002G029082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 1 4 q11EdgeS002G029082P01LogH2 q11EdgeS002G029082P01LogH1 q11EdgeS002G029082P01LogH2_exact hBridge32
theorem q11EdgeS002G029082P01LogH0_exact : hsum (q11EdgeS002G029082P01LogY ^ 2) 0 6 = q11EdgeS002G029082P01LogH0 := by
  have hBridge1 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt2 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge6 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge8 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P01LogH0 = N3.frac (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548) (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P01LogH1 = N3.frac (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963) (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465) := rfl
  have hInt19 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2415185095027923241 : Int) * (160901092633752008403635483748244592907674561030789058080128789493704744422490795817268112963 : Int) * (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) = (388605920702745024609550746226763812093812128006937456681448299354522728560055138393906906358901255964881073083 : Int) * 19319065182618890082601 * 482667070111424349922000065500891634081071837349644181812046887225227788648802920033085239465 := rfl
  have hBridge23 : ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH1) = N3.frac (388605920702745024609550746226763812093812128006937456681448299354522728560055138393906906358901255964881073083) (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 + (388605920702745024609550746226763812093812128006937456681448299354522728560055138393906906358901255964881073083 : Int) * 1) * (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) = (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548 : Int) * 1 * 9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH1)) = N3.frac (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548) (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548 : Int) * 9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 = (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548 : Int) * 9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P01LogY ^ 2) * q11EdgeS002G029082P01LogH1)) = q11EdgeS002G029082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 0 5 q11EdgeS002G029082P01LogH1 q11EdgeS002G029082P01LogH0 q11EdgeS002G029082P01LogH1_exact hBridge32
theorem q11EdgeS002G029082P01LogP0_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P01LogP0 := by
  have hBridge1 : q11EdgeS002G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P01LogP1_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P01LogP1 := by
  have hBridge1 : q11EdgeS002G029082P01LogP1 = N3.frac (2415185095027923241) (19319065182618890082601) := rfl
  have hBridge2 : q11EdgeS002G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt4 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge8 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge10 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2415185095027923241 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 1 * 19319065182618890082601 := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogP0 * (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2415185095027923241 : Int) * 19319065182618890082601 = (2415185095027923241 : Int) * 19319065182618890082601 := rfl
  have hBridge19 : (q11EdgeS002G029082P01LogP0 * (q11EdgeS002G029082P01LogY ^ 2)) = q11EdgeS002G029082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 0 q11EdgeS002G029082P01LogP0 q11EdgeS002G029082P01LogP1 q11EdgeS002G029082P01LogP0_exact hBridge19
theorem q11EdgeS002G029082P01LogP2_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P01LogP2 := by
  have hBridge1 : q11EdgeS002G029082P01LogP2 = N3.frac (5833119043245038615935365497387944081) (373226279530277448816907191131105872602925201) := rfl
  have hBridge2 : q11EdgeS002G029082P01LogP1 = N3.frac (2415185095027923241) (19319065182618890082601) := rfl
  have hBridge3 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt4 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge8 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge10 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge9.trans hBridge8
  have hInt11 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373226279530277448816907191131105872602925201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2415185095027923241 : Int) * (2415185095027923241 : Int) * (373226279530277448816907191131105872602925201 : Int) = (5833119043245038615935365497387944081 : Int) * 19319065182618890082601 * 19319065182618890082601 := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogP1 * (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (5833119043245038615935365497387944081) (373226279530277448816907191131105872602925201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373226279530277448816907191131105872602925201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373226279530277448816907191131105872602925201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5833119043245038615935365497387944081 : Int) * 373226279530277448816907191131105872602925201 = (5833119043245038615935365497387944081 : Int) * 373226279530277448816907191131105872602925201 := rfl
  have hBridge19 : (q11EdgeS002G029082P01LogP1 * (q11EdgeS002G029082P01LogY ^ 2)) = q11EdgeS002G029082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 1 q11EdgeS002G029082P01LogP1 q11EdgeS002G029082P01LogP2 q11EdgeS002G029082P01LogP1_exact hBridge19
theorem q11EdgeS002G029082P01LogP3_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P01LogP3 := by
  have hBridge1 : q11EdgeS002G029082P01LogP3 = N3.frac (14088062170768957286732744867995693628331321128068286521) (7210382822111768419205856134885109901803380970105152142521114527801) := rfl
  have hBridge2 : q11EdgeS002G029082P01LogP2 = N3.frac (5833119043245038615935365497387944081) (373226279530277448816907191131105872602925201) := rfl
  have hBridge3 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt4 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge8 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge10 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge9.trans hBridge8
  have hInt11 : (373226279530277448816907191131105872602925201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7210382822111768419205856134885109901803380970105152142521114527801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5833119043245038615935365497387944081 : Int) * (2415185095027923241 : Int) * (7210382822111768419205856134885109901803380970105152142521114527801 : Int) = (14088062170768957286732744867995693628331321128068286521 : Int) * 373226279530277448816907191131105872602925201 * 19319065182618890082601 := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogP2 * (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (14088062170768957286732744867995693628331321128068286521) (7210382822111768419205856134885109901803380970105152142521114527801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7210382822111768419205856134885109901803380970105152142521114527801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7210382822111768419205856134885109901803380970105152142521114527801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14088062170768957286732744867995693628331321128068286521 : Int) * 7210382822111768419205856134885109901803380970105152142521114527801 = (14088062170768957286732744867995693628331321128068286521 : Int) * 7210382822111768419205856134885109901803380970105152142521114527801 := rfl
  have hBridge19 : (q11EdgeS002G029082P01LogP2 * (q11EdgeS002G029082P01LogY ^ 2)) = q11EdgeS002G029082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 2 q11EdgeS002G029082P01LogP2 q11EdgeS002G029082P01LogP3 q11EdgeS002G029082P01LogP2_exact hBridge19
theorem q11EdgeS002G029082P01LogP4_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P01LogP4 := by
  have hBridge1 : q11EdgeS002G029082P01LogP4 = N3.frac (34025277772667914682825931403257086312872833450315171655416047123982934561) (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401) := rfl
  have hBridge2 : q11EdgeS002G029082P01LogP3 = N3.frac (14088062170768957286732744867995693628331321128068286521) (7210382822111768419205856134885109901803380970105152142521114527801) := rfl
  have hBridge3 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt4 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge8 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge10 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge9.trans hBridge8
  have hInt11 : (7210382822111768419205856134885109901803380970105152142521114527801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14088062170768957286732744867995693628331321128068286521 : Int) * (2415185095027923241 : Int) * (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 : Int) = (34025277772667914682825931403257086312872833450315171655416047123982934561 : Int) * 7210382822111768419205856134885109901803380970105152142521114527801 * 19319065182618890082601 := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogP3 * (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (34025277772667914682825931403257086312872833450315171655416047123982934561) (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34025277772667914682825931403257086312872833450315171655416047123982934561 : Int) * 139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 = (34025277772667914682825931403257086312872833450315171655416047123982934561 : Int) * 139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 := rfl
  have hBridge19 : (q11EdgeS002G029082P01LogP3 * (q11EdgeS002G029082P01LogY ^ 2)) = q11EdgeS002G029082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 3 q11EdgeS002G029082P01LogP3 q11EdgeS002G029082P01LogP4 q11EdgeS002G029082P01LogP3_exact hBridge19
theorem q11EdgeS002G029082P01LogP5_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P01LogP5 := by
  have hBridge1 : q11EdgeS002G029082P01LogP5 = N3.frac (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201) (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001) := rfl
  have hBridge2 : q11EdgeS002G029082P01LogP4 = N3.frac (34025277772667914682825931403257086312872833450315171655416047123982934561) (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401) := rfl
  have hBridge3 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt4 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge8 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge10 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge9.trans hBridge8
  have hInt11 : (139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34025277772667914682825931403257086312872833450315171655416047123982934561 : Int) * (2415185095027923241 : Int) * (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 : Int) = (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201 : Int) * 139297855732012799400288619192176517772315104574211885082841814495015234819279342000890401 * 19319065182618890082601 := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogP4 * (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201) (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201 : Int) * 2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 = (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201 : Int) * 2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 := rfl
  have hBridge19 : (q11EdgeS002G029082P01LogP4 * (q11EdgeS002G029082P01LogY ^ 2)) = q11EdgeS002G029082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 4 q11EdgeS002G029082P01LogP4 q11EdgeS002G029082P01LogP5 q11EdgeS002G029082P01LogP4_exact hBridge19
theorem q11EdgeS002G029082P01LogP6_exact : (q11EdgeS002G029082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P01LogP6 := by
  have hBridge1 : q11EdgeS002G029082P01LogP6 = N3.frac (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441) (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601) := rfl
  have hBridge2 : q11EdgeS002G029082P01LogP5 = N3.frac (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201) (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001) := rfl
  have hBridge3 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hInt4 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge8 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge10 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge9.trans hBridge8
  have hInt11 : (2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82177343730732441958030991399294936359601589785690775165313325101751751825197900656634032201 : Int) * (2415185095027923241 : Int) * (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 : Int) = (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441 : Int) * 2691104354685797657112593926527268198088223299289426403775448430517747625857330296161329162235341970890438013001 * 19319065182618890082601 := rfl
  have hBridge15 : (q11EdgeS002G029082P01LogP5 * (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441) (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441 : Int) * 51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 = (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441 : Int) * 51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 := rfl
  have hBridge19 : (q11EdgeS002G029082P01LogP5 * (q11EdgeS002G029082P01LogY ^ 2)) = q11EdgeS002G029082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01LogY ^ 2) 5 q11EdgeS002G029082P01LogP5 q11EdgeS002G029082P01LogP6 q11EdgeS002G029082P01LogP5_exact hBridge19
def q11EdgeS002G029082P01LogPositive : QI := ⟨((1548835158675 : Rat) / 1099511627776), ((1548835158677 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P01LogPositive_exact : logPos q11EdgeS002G029082P01LogArgument q11EdgeS002G029082P01LogK = q11EdgeS002G029082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P01LogArgument q11EdgeS002G029082P01LogK q11EdgeS002G029082P01LogDown q11EdgeS002G029082P01LogUp q11EdgeS002G029082P01LogY q11EdgeS002G029082P01LogH0 q11EdgeS002G029082P01LogP6 q11EdgeS002G029082P01LogPositive
    q11EdgeS002G029082P01LogDown_exact q11EdgeS002G029082P01LogUp_exact q11EdgeS002G029082P01LogY_exact q11EdgeS002G029082P01LogH0_exact q11EdgeS002G029082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01LogDown = N3.frac (70273563315) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G029082P01LogUp = N3.frac (1124377013041) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P01LogY = N3.frac (1554086579) (138993040051) := rfl
  have hBridge7 : q11EdgeS002G029082P01LogH0 = N3.frac (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548) (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465) := rfl
  have hBridge8 : q11EdgeS002G029082P01LogP6 = N3.frac (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441) (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70273563315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70273563314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (138993040051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138993040050 rfl
  have hInt15 : (0 : Int) * 138993040051 ≤ (1554086579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1554086579 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G029082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1554086579 : Int) * (9325065194906991626919747506163211070187787544165869426538610260043350046324209531337399454051818830391332596121548 : Int) * (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) = (14491958667704974840661354709396966107723067632091547425650080630445070265191482315435332412303858814850647305557725199504292 : Int) * 138993040051 * 9324676588986288881895137955416984306375693732037862489081928811743995523595649476199005547145459929135367715048465 := rfl
  have hBridge21 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0) = N3.frac (14491958667704974840661354709396966107723067632091547425650080630445070265191482315435332412303858814850647305557725199504292) (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14491958667704974840661354709396966107723067632091547425650080630445070265191482315435332412303858814850647305557725199504292 : Int) * (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) = (28983917335409949681322709418793932215446135264183094851300161260890140530382964630870664824607717629701294611115450399008584 : Int) * 1 * 1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) = N3.frac (28983917335409949681322709418793932215446135264183094851300161260890140530382964630870664824607717629701294611115450399008584) (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7226195396248419778466864451767291419335771149964182982555884461699496028797112813941394144461460127456145945933225405873783202298475564913715651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1554086579 : Int) * (198473495727451345023722147058962935062994759526753422313829885657058048215684578779580418294334494424950283441 : Int) * (7226195396248419778466864451767291419335771149964182982555884461699496028797112813941394144461460127456145945933225405873783202298475564913715651 : Int) = (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * 138993040051 * 51989620441404469863780492093089598749607905645737223925912304972090462049182457261407397263414649158130499475862747750569259201895601 := rfl
  have hBridge31 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) = N3.frac (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339) (7226195396248419778466864451767291419335771149964182982555884461699496028797112813941394144461460127456145945933225405873783202298475564913715651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (138993040051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1554086579 : Int) * (1554086579 : Int) * (19319065182618890082601 : Int) = (2415185095027923241 : Int) * 138993040051 * 138993040051 := rfl
  have hBridge36 : (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) = N3.frac (2415185095027923241) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G029082P01LogY ^ 2) = (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogY) := pow_two q11EdgeS002G029082P01LogY
  have hBridge38 : (q11EdgeS002G029082P01LogY ^ 2) = N3.frac (2415185095027923241) (19319065182618890082601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19319065182618890082601 - (2415185095027923241 : Int) * 1) * (19319065182618890082601 : Int) = (19316649997523862159360 : Int) * 1 * 19319065182618890082601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2)) = N3.frac (19316649997523862159360) (19319065182618890082601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7226195396248419778466864451767291419335771149964182982555884461699496028797112813941394144461460127456145945933225405873783202298475564913715651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19319065182618890082601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7225292008882115923543618175643250108713848708780133874821203016715608434165099711114618371400917952811165958149402542738303407613299230360207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19316649997523862159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * 19319065182618890082601 * (7225292008882115923543618175643250108713848708780133874821203016715608434165099711114618371400917952811165958149402542738303407613299230360207360 : Int) = (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * 7226195396248419778466864451767291419335771149964182982555884461699496028797112813941394144461460127456145945933225405873783202298475564913715651 * (19316649997523862159360 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))) = N3.frac (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339) (7225292008882115923543618175643250108713848708780133874821203016715608434165099711114618371400917952811165958149402542738303407613299230360207360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7225292008882115923543618175643250108713848708780133874821203016715608434165099711114618371400917952811165958149402542738303407613299230360207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * (3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 : Int) = (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * 1 * 7225292008882115923543618175643250108713848708780133874821203016715608434165099711114618371400917952811165958149402542738303407613299230360207360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2)))) = N3.frac (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339) (3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G029082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G029082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G029082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G029082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1124377013041 : Int) * 68719476736 - (70273563315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G029082P01LogUp - q11EdgeS002G029082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124377013040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70273563315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1124377013040 : Int) = (1 : Int) * 1099511627776 * (70273563315 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G029082P01LogUp - q11EdgeS002G029082P01LogDown) / q11EdgeS002G029082P01LogDown) = N3.frac (1) (1124377013040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28983917335409949681322709418793932215446135264183094851300161260890140530382964630870664824607717629701294611115450399008584 : Int) * 3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 - (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * 1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715) * (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) = (18662406224175947667584330731921402665854305210905574819988320981672094260206477800054336179102108315761899549573783257815143095051308991414341899 : Int) * 1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 * 3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) = N3.frac (18662406224175947667584330731921402665854305210905574819988320981672094260206477800054336179102108315761899549573783257815143095051308991414341899) (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G029082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((18662406224175947667584330731921402665854305210905574819988320981672094260206477800054336179102108315761899549573783257815143095051308991414341899 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080) * (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 : Int) = (112109611271382479071535101380575922358395730815536329900244115562138358274251142511670318900716396484148077018723177857652377499548162323368921517958858995365147 : Int) * 834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogK : Rat) * L2.lo)) = N3.frac (112109611271382479071535101380575922358395730815536329900244115562138358274251142511670318900716396484148077018723177857652377499548162323368921517958858995365147) (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28983917335409949681322709418793932215446135264183094851300161260890140530382964630870664824607717629701294611115450399008584 : Int) * 3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 + (308444995997245977176865025369398619039848675327859885060242151388738509355930301178614127322431309522565558237904038339 : Int) * 1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715) * (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) = (18662406224175947667584473233509553393495760922547295482150317391760095731473375631928277776293430755561044069300606221080142520339214903080054517 : Int) * 1296065146595593316051106918619443152101715253550048282793395081551064008969894823174685549260760080653127786618343651151071715 * 3612646004441057961771809087821625054356924354390066937410601508357804217082549855557309185700458976405582979074701271369151703806649615180103680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) = N3.frac (18662406224175947667584473233509553393495760922547295482150317391760095731473375631928277776293430755561044069300606221080142520339214903080054517) (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124377013040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18662406224175947667584473233509553393495760922547295482150317391760095731473375631928277776293430755561044069300606221080142520339214903080054517 : Int) * 1124377013040 + (1 : Int) * 834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080) * (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) = (18662406224918155323332942437530312870838406496948364906083891428269241251482585348265390964839427732782212272301607042898096175723626339250138869 : Int) * 834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 * 1124377013040 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogUp - q11EdgeS002G029082P01LogDown) / q11EdgeS002G029082P01LogDown)) = N3.frac (18662406224918155323332942437530312870838406496948364906083891428269241251482585348265390964839427732782212272301607042898096175723626339250138869) (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G029082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18662406224918155323332942437530312870838406496948364906083891428269241251482585348265390964839427732782212272301607042898096175723626339250138869 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080) * (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 : Int) = (112109611271453261509567027932362409840783528846829853770827503842847182233254572443794681878128568558493454899441545990451748495737740316304898028689475767274213 : Int) * 834521227025884389169287899286795387556449525864105462541848948430652774146069016633738421896806023549689668166255993686274043579336061106603950080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogUp - q11EdgeS002G029082P01LogDown) / q11EdgeS002G029082P01LogDown)) + ((q11EdgeS002G029082P01LogK : Rat) * L2.hi)) = N3.frac (112109611271453261509567027932362409840783528846829853770827503842847182233254572443794681878128568558493454899441545990451748495737740316304898028689475767274213) (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1548835158675 : Int) * 79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 ≤ (112109611271382479071535101380575922358395730815536329900244115562138358274251142511670318900716396484148077018723177857652377499548162323368921517958858995365147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59017074446485465591733360728830747122287212041819393257795811160183153214855015971552896301044617678961776882483667667243056856377128966137870993592817467523072 rfl
  have hInt114 : (112109611271382479071535101380575922358395730815536329900244115562138358274251142511670318900716396484148077018723177857652377499548162323368921517958858995365147 : Int) * 1099511627776 < ((1548835158675 : Int)+1) * 79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20569071624556060169803037137112721692224041874358877324579614982571666096865738330828468702236596419938986454294591007976864597035505035270129006407182532476927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogK : Rat) * L2.lo))) = N3.frac (1548835158675) 1099511627776 := root129_rdn_cert (1548835158675 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1548835158677 : Int)-1) * 79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 < (112109611271453261509567027932362409840783528846829853770827503842847182233254572443794681878128568558493454899441545990451748495737740316304898028689475767274213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57257042033881352642232575424543222975646575917894333943021435267918269340353792630698768837060326830539123462347548641348727902507057630251048915776486179340287 rfl
  have hInt118 : (112109611271453261509567027932362409840783528846829853770827503842847182233254572443794681878128568558493454899441545990451748495737740316304898028689475767274213 : Int) * 1099511627776 ≤ (1548835158677 : Int) * 79586146071041525761536397865943468814511253916178270582375426142754819311720754302381365003281214098900763336778258675219921453412634001408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22329104037160173119303822441400245838864677998283936639353990874836549971366961671682596166220887268361639874430710033871193550905576371156951084223513820659712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogUp - q11EdgeS002G029082P01LogDown) / q11EdgeS002G029082P01LogDown)) + ((q11EdgeS002G029082P01LogK : Rat) * L2.hi))) = N3.frac (1548835158677) 1099511627776 := root129_rup_cert (1548835158677 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G029082P01LogPositive.lo = N3.frac (1548835158675) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G029082P01LogPositive.hi = N3.frac (1548835158677) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1548835158675 : Int) * 1099511627776 = (1548835158675 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogK : Rat) * L2.lo))) = q11EdgeS002G029082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1548835158677 : Int) * 1099511627776 = (1548835158677 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082P01LogY * q11EdgeS002G029082P01LogP6) / ((1 : Rat) - (q11EdgeS002G029082P01LogY ^ 2))))) + ((q11EdgeS002G029082P01LogUp - q11EdgeS002G029082P01LogDown) / q11EdgeS002G029082P01LogDown)) + ((q11EdgeS002G029082P01LogK : Rat) * L2.hi))) = q11EdgeS002G029082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G029082P01LogValue : QI := ⟨((1548835158675 : Rat) / 1099511627776), ((1548835158677 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P01LogValue_exact : logI q11EdgeS002G029082P01LogArgument = q11EdgeS002G029082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P01LogArgument q11EdgeS002G029082P01LogK q11EdgeS002G029082P01LogPositive q11EdgeS002G029082P01LogValue q11EdgeS002G029082P01LogK_exact q11EdgeS002G029082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01LogArgument = N3.frac (395645350284935447353750414785609702449) (96723932023762928353251828649506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96723932023762928353251828649506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96723932023762928353251828649506249999 rfl
  have hInt7 : (0 : Int) * 96723932023762928353251828649506250000 < (395645350284935447353750414785609702449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395645350284935447353750414785609702448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P01LogPositive.lo = N3.frac (1548835158675) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082P01LogPositive.hi = N3.frac (1548835158677) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082P01LogValue.lo = N3.frac (1548835158675) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082P01LogValue.hi = N3.frac (1548835158677) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1548835158675 : Int) * 1099511627776 = (1548835158675 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082P01LogPositive.lo = q11EdgeS002G029082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1548835158677 : Int) * 1099511627776 = (1548835158677 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082P01LogPositive.hi = q11EdgeS002G029082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P01AtanMagnitude : Rat := ((19801542800055387143 : Rat) / 1882618660937500000)
def q11EdgeS002G029082P01AtanReduced : Rat := ((1882618660937500000 : Rat) / 19801542800055387143)
def q11EdgeS002G029082P01AtanRatio : Rat := ((1882618660937500000 : Rat) / 19801542800055387143)
def q11EdgeS002G029082P01AtanDown : Rat := ((104535345011 : Rat) / 1099511627776)
def q11EdgeS002G029082P01AtanUp : Rat := ((26133836253 : Rat) / 274877906944)
def q11EdgeS002G029082P01AtanIndex : Nat := 0
theorem q11EdgeS002G029082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P01AtanArgument = q11EdgeS002G029082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P01AtanArgument = N3.frac (19801542800055387143) (1882618660937500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt5 : (0 : Int) * 1882618660937500000 ≤ (19801542800055387143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19801542800055387143 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P01AtanMagnitude = N3.frac (19801542800055387143) (1882618660937500000) := rfl
  have hInt8 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19801542800055387143 : Int) * 1882618660937500000 = (19801542800055387143 : Int) * 1882618660937500000 := rfl
  have hBridge11 : q11EdgeS002G029082P01AtanArgument = q11EdgeS002G029082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P01AtanMagnitude = q11EdgeS002G029082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P01AtanMagnitude = N3.frac (19801542800055387143) (1882618660937500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt5 : (1 : Int) * 1882618660937500000 < (19801542800055387143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17918924139117887142 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1882618660937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1882618660937500000 * (19801542800055387143 : Int) = (1882618660937500000 : Int) * 1 * (19801542800055387143 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P01AtanMagnitude) = N3.frac (1882618660937500000) (19801542800055387143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P01AtanReduced = N3.frac (1882618660937500000) (19801542800055387143) := rfl
  have hInt14 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1882618660937500000 : Int) * 19801542800055387143 = (1882618660937500000 : Int) * 19801542800055387143 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P01AtanMagnitude) = q11EdgeS002G029082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P01AtanIndex_exact : atIdx q11EdgeS002G029082P01AtanReduced = q11EdgeS002G029082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P01AtanReduced = N3.frac (1882618660937500000) (19801542800055387143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19801542800055387143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19801542800055387142 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1882618660937500000 : Int) * 8 < (1 : Int) * 19801542800055387143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4740593512555387142 rfl
  have hBridge13 : q11EdgeS002G029082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082P01AtanIndex]
theorem q11EdgeS002G029082P01AtanRatio_exact : (q11EdgeS002G029082P01AtanReduced - (q11EdgeS002G029082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P01AtanReduced * ((q11EdgeS002G029082P01AtanIndex : Rat) / 4)) = q11EdgeS002G029082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P01AtanReduced = N3.frac (1882618660937500000) (19801542800055387143) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1882618660937500000 : Int) * 1 - (0 : Int) * 19801542800055387143) * (19801542800055387143 : Int) = (1882618660937500000 : Int) * 19801542800055387143 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082P01AtanReduced - ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1882618660937500000) (19801542800055387143) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1882618660937500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19801542800055387143 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082P01AtanReduced * ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P01AtanReduced * ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1882618660937500000 : Int) * 1 * (19801542800055387143 : Int) = (1882618660937500000 : Int) * 19801542800055387143 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P01AtanReduced - ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P01AtanReduced * ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1882618660937500000) (19801542800055387143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P01AtanRatio = N3.frac (1882618660937500000) (19801542800055387143) := rfl
  have hInt35 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19801542800055387143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1882618660937500000 : Int) * 19801542800055387143 = (1882618660937500000 : Int) * 19801542800055387143 := rfl
  have hBridge38 : ((q11EdgeS002G029082P01AtanReduced - ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P01AtanReduced * ((q11EdgeS002G029082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P01AtanDown_exact : rdn q11EdgeS002G029082P01AtanRatio = q11EdgeS002G029082P01AtanDown := by
  have hBridge1 : q11EdgeS002G029082P01AtanRatio = N3.frac (1882618660937500000) (19801542800055387143) := rfl
  have hInt2 : 0 < (19801542800055387143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104535345011 : Int) * 19801542800055387143 ≤ (1882618660937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14991166297321406427 rfl
  have hInt4 : (1882618660937500000 : Int) * 1099511627776 < ((104535345011 : Int)+1) * 19801542800055387143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4810376502733980715 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P01AtanRatio) = N3.frac (104535345011) 1099511627776 := root129_rdn_cert (104535345011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104535345011 : Int) * 1099511627776 = (104535345011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P01AtanRatio) = q11EdgeS002G029082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P01AtanUp_exact : rup q11EdgeS002G029082P01AtanRatio = q11EdgeS002G029082P01AtanUp := by
  have hBridge1 : q11EdgeS002G029082P01AtanRatio = N3.frac (1882618660937500000) (19801542800055387143) := rfl
  have hInt2 : 0 < (19801542800055387143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104535345012 : Int)-1) * 19801542800055387143 < (1882618660937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14991166297321406426 rfl
  have hInt4 : (1882618660937500000 : Int) * 1099511627776 ≤ (104535345012 : Int) * 19801542800055387143 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4810376502733980716 rfl
  have hBridge5 : (rup q11EdgeS002G029082P01AtanRatio) = N3.frac (104535345012) 1099511627776 := root129_rup_cert (104535345012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P01AtanUp = N3.frac (26133836253) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104535345012 : Int) * 274877906944 = (26133836253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P01AtanRatio) = q11EdgeS002G029082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P01AtanH0 : Rat := ((8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G029082P01AtanH1 : Rat := ((2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G029082P01AtanH2 : Rat := ((1216574657269932197808062462191752825029066305909516769284922774792670649693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G029082P01AtanH3 : Rat := ((143678960912339287660052634758674956270860892695215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G029082P01AtanH4 : Rat := ((13199835270551801698456847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P01AtanP1 : Rat := ((10927638356568802590121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082P01AtanP2 : Rat := ((119413280051953720737920308948680358326794641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082P01AtanP3 : Rat := ((1304905139379421734461006209541121702388603023808049377556462341561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082P01AtanP4 : Rat := ((14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082P01AtanP5 : Rat := ((155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082P01AtanP6 : Rat := ((1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082P01AtanH6_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 6 0 = q11EdgeS002G029082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P01AtanH5_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 5 1 = q11EdgeS002G029082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10927638356568802590121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH6)) = q11EdgeS002G029082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P01AtanDown ^ 2) 5 0 q11EdgeS002G029082P01AtanH6 q11EdgeS002G029082P01AtanH5 q11EdgeS002G029082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7e9dfa07916b597 : q11EdgeS002G029082P01AtanH4 = N3.frac (13199835270551801698456847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanH4_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 4 2 = q11EdgeS002G029082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH4 = N3.frac (13199835270551801698456847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7e9dfa07916b597
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10927638356568802590121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10927638356568802590121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH5) = N3.frac (-10927638356568802590121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10927638356568802590121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199835270551801698456847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH5)) = N3.frac (13199835270551801698456847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199835270551801698456847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199835270551801698456847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH5)) = q11EdgeS002G029082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P01AtanDown ^ 2) 4 1 q11EdgeS002G029082P01AtanH5 q11EdgeS002G029082P01AtanH4 q11EdgeS002G029082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7998dde9e0344690 : q11EdgeS002G029082P01AtanH3 = N3.frac (143678960912339287660052634758674956270860892695215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanH3_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 3 3 = q11EdgeS002G029082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH3 = N3.frac (143678960912339287660052634758674956270860892695215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7998dde9e0344690
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P01AtanH4 = N3.frac (13199835270551801698456847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7e9dfa07916b597
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10927638356568802590121 : Int) * (13199835270551801698456847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-144243026202871606016023382891008953582347008487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH4) = N3.frac (-144243026202871606016023382891008953582347008487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-144243026202871606016023382891008953582347008487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143678960912339287660052634758674956270860892695215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH4)) = N3.frac (143678960912339287660052634758674956270860892695215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143678960912339287660052634758674956270860892695215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143678960912339287660052634758674956270860892695215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH4)) = q11EdgeS002G029082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P01AtanDown ^ 2) 3 2 q11EdgeS002G029082P01AtanH4 q11EdgeS002G029082P01AtanH3 q11EdgeS002G029082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_536e31a9f10fcc44 : q11EdgeS002G029082P01AtanH2 = N3.frac (1216574657269932197808062462191752825029066305909516769284922774792670649693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanH2_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 2 4 = q11EdgeS002G029082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH2 = N3.frac (1216574657269932197808062462191752825029066305909516769284922774792670649693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_536e31a9f10fcc44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P01AtanH3 = N3.frac (143678960912339287660052634758674956270860892695215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7998dde9e0344690
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10927638356568802590121 : Int) * (143678960912339287660052634758674956270860892695215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1570071724297628518632541164617941287876006925057433738670064540622971015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH3) = N3.frac (-1570071724297628518632541164617941287876006925057433738670064540622971015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1570071724297628518632541164617941287876006925057433738670064540622971015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216574657269932197808062462191752825029066305909516769284922774792670649693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH3)) = N3.frac (1216574657269932197808062462191752825029066305909516769284922774792670649693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216574657269932197808062462191752825029066305909516769284922774792670649693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216574657269932197808062462191752825029066305909516769284922774792670649693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH3)) = q11EdgeS002G029082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P01AtanDown ^ 2) 2 3 q11EdgeS002G029082P01AtanH3 q11EdgeS002G029082P01AtanH2 q11EdgeS002G029082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0d8f086464d467f7 : q11EdgeS002G029082P01AtanH1 = N3.frac (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanH1_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 1 5 = q11EdgeS002G029082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH1 = N3.frac (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d8f086464d467f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P01AtanH2 = N3.frac (1216574657269932197808062462191752825029066305909516769284922774792670649693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_536e31a9f10fcc44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10927638356568802590121 : Int) * (1216574657269932197808062462191752825029066305909516769284922774792670649693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13294287888412456146417467784657678044970203420765616745374707273355085790596199859020274253482853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH2) = N3.frac (-13294287888412456146417467784657678044970203420765616745374707273355085790596199859020274253482853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13294287888412456146417467784657678044970203420765616745374707273355085790596199859020274253482853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH2)) = N3.frac (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH2)) = q11EdgeS002G029082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P01AtanDown ^ 2) 1 4 q11EdgeS002G029082P01AtanH2 q11EdgeS002G029082P01AtanH1 q11EdgeS002G029082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08120758f210673f : q11EdgeS002G029082P01AtanH0 = N3.frac (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanH0_exact : hsum (-q11EdgeS002G029082P01AtanDown ^ 2) 0 6 = q11EdgeS002G029082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge8 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (-10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P01AtanH0 = N3.frac (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08120758f210673f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P01AtanH1 = N3.frac (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d8f086464d467f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10927638356568802590121 : Int) * (2453770738600238689019832602841175014321153519901168332543458349761308697486043635417500936158262427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26813919241354129200567213795809852889838587957969357790554719167224882132544007934318669764703237327298611943652435683667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH1) = N3.frac (-26813919241354129200567213795809852889838587957969357790554719167224882132544007934318669764703237327298611943652435683667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26813919241354129200567213795809852889838587957969357790554719167224882132544007934318669764703237327298611943652435683667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH1)) = N3.frac (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P01AtanDown ^ 2)) * q11EdgeS002G029082P01AtanH1)) = q11EdgeS002G029082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P01AtanDown ^ 2) 0 5 q11EdgeS002G029082P01AtanH1 q11EdgeS002G029082P01AtanH0 q11EdgeS002G029082P01AtanH1_exact hBridge33
theorem q11EdgeS002G029082P01AtanP0_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56547cc9adfddac7 : q11EdgeS002G029082P01AtanP1 = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanP1_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP1 = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56547cc9adfddac7
  have hBridge2 : q11EdgeS002G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge10 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10927638356568802590121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01AtanP0 * (q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10927638356568802590121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10927638356568802590121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P01AtanP0 * (q11EdgeS002G029082P01AtanDown ^ 2)) = q11EdgeS002G029082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01AtanDown ^ 2) 0 q11EdgeS002G029082P01AtanP0 q11EdgeS002G029082P01AtanP1 q11EdgeS002G029082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11fb7100524a2006 : q11EdgeS002G029082P01AtanP2 = N3.frac (119413280051953720737920308948680358326794641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanP2_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP2 = N3.frac (119413280051953720737920308948680358326794641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11fb7100524a2006
  have hBridge2 : q11EdgeS002G029082P01AtanP1 = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56547cc9adfddac7
  have hBridge3 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge10 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10927638356568802590121 : Int) * (10927638356568802590121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119413280051953720737920308948680358326794641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01AtanP1 * (q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (119413280051953720737920308948680358326794641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119413280051953720737920308948680358326794641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119413280051953720737920308948680358326794641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P01AtanP1 * (q11EdgeS002G029082P01AtanDown ^ 2)) = q11EdgeS002G029082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01AtanDown ^ 2) 1 q11EdgeS002G029082P01AtanP1 q11EdgeS002G029082P01AtanP2 q11EdgeS002G029082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0260c7d872b0b217 : q11EdgeS002G029082P01AtanP3 = N3.frac (1304905139379421734461006209541121702388603023808049377556462341561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanP3_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP3 = N3.frac (1304905139379421734461006209541121702388603023808049377556462341561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0260c7d872b0b217
  have hBridge2 : q11EdgeS002G029082P01AtanP2 = N3.frac (119413280051953720737920308948680358326794641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11fb7100524a2006
  have hBridge3 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge10 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119413280051953720737920308948680358326794641 : Int) * (10927638356568802590121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1304905139379421734461006209541121702388603023808049377556462341561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01AtanP2 * (q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (1304905139379421734461006209541121702388603023808049377556462341561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1304905139379421734461006209541121702388603023808049377556462341561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1304905139379421734461006209541121702388603023808049377556462341561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P01AtanP2 * (q11EdgeS002G029082P01AtanDown ^ 2)) = q11EdgeS002G029082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01AtanDown ^ 2) 2 q11EdgeS002G029082P01AtanP2 q11EdgeS002G029082P01AtanP3 q11EdgeS002G029082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7a1cdca553c40b48 : q11EdgeS002G029082P01AtanP4 = N3.frac (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanP4_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP4 = N3.frac (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a1cdca553c40b48
  have hBridge2 : q11EdgeS002G029082P01AtanP3 = N3.frac (1304905139379421734461006209541121702388603023808049377556462341561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0260c7d872b0b217
  have hBridge3 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge10 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1304905139379421734461006209541121702388603023808049377556462341561 : Int) * (10927638356568802590121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01AtanP3 * (q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P01AtanP3 * (q11EdgeS002G029082P01AtanDown ^ 2)) = q11EdgeS002G029082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01AtanDown ^ 2) 3 q11EdgeS002G029082P01AtanP3 q11EdgeS002G029082P01AtanP4 q11EdgeS002G029082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40f299e2125a9017 : q11EdgeS002G029082P01AtanP5 = N3.frac (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanP5_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP5 = N3.frac (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40f299e2125a9017
  have hBridge2 : q11EdgeS002G029082P01AtanP4 = N3.frac (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a1cdca553c40b48
  have hBridge3 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge10 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14259531452766328405737358038864357290148569707400743872140794553994334139517693386318881 : Int) * (10927638356568802590121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01AtanP4 * (q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P01AtanP4 * (q11EdgeS002G029082P01AtanDown ^ 2)) = q11EdgeS002G029082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01AtanDown ^ 2) 4 q11EdgeS002G029082P01AtanP4 q11EdgeS002G029082P01AtanP5 q11EdgeS002G029082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_014cc2699da23672 : q11EdgeS002G029082P01AtanP6 = N3.frac (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanP6_exact : (q11EdgeS002G029082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P01AtanP6 = N3.frac (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_014cc2699da23672
  have hBridge2 : q11EdgeS002G029082P01AtanP5 = N3.frac (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40f299e2125a9017
  have hBridge3 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104535345011 : Int) * (104535345011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10927638356568802590121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P01AtanDown ^ 2) = (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanDown) := pow_two q11EdgeS002G029082P01AtanDown
  have hBridge10 : (q11EdgeS002G029082P01AtanDown ^ 2) = N3.frac (10927638356568802590121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155823002849948591016073237735357795254473318681156540966610768617540201545172709833902129442445326978446374601 : Int) * (10927638356568802590121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P01AtanP5 * (q11EdgeS002G029082P01AtanDown ^ 2)) = N3.frac (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P01AtanP5 * (q11EdgeS002G029082P01AtanDown ^ 2)) = q11EdgeS002G029082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P01AtanDown ^ 2) 5 q11EdgeS002G029082P01AtanP5 q11EdgeS002G029082P01AtanP6 q11EdgeS002G029082P01AtanP5_exact hBridge19
def q11EdgeS002G029082P01AtanSeries : QI := ⟨((14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Rat) / (45045 * 2 ^ 520)), ((14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P01AtanShifted : QI := ⟨((14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Rat) / (45045 * 2 ^ 520)), ((14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P01AtanPositive : QI := ⟨((4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G029082P01AtanValue : QI := ⟨((1622886753433 : Rat) / 1099511627776), ((1622886753435 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2168130d1fac2eb1 : q11EdgeS002G029082P01AtanSeries.lo = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d111831cf50eca8c : q11EdgeS002G029082P01AtanSeries.hi = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanSeries_exact : atser q11EdgeS002G029082P01AtanRatio = q11EdgeS002G029082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P01AtanRatio q11EdgeS002G029082P01AtanDown q11EdgeS002G029082P01AtanUp q11EdgeS002G029082P01AtanH0 q11EdgeS002G029082P01AtanP6 q11EdgeS002G029082P01AtanSeries
    q11EdgeS002G029082P01AtanDown_exact q11EdgeS002G029082P01AtanUp_exact q11EdgeS002G029082P01AtanH0_exact q11EdgeS002G029082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01AtanDown = N3.frac (104535345011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P01AtanUp = N3.frac (26133836253) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G029082P01AtanH0 = N3.frac (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08120758f210673f
  have hBridge7 : q11EdgeS002G029082P01AtanP6 = N3.frac (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_014cc2699da23672
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104535345011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104535345011 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (104535345011 : Int) * (8920681908329784133957192717194626291662591984195290114167679951246119128155810731457402479350974348598105878941917628864173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (932526561020639859210368981396956811434160565870377711285756002808940722436574198977315839028840906889713982236300758963259376612190903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanH0) = N3.frac (932526561020639859210368981396956811434160565870377711285756002808940722436574198977315839028840906889713982236300758963259376612190903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104535345011 : Int) * (1702777422778828063436881648463639389572879528082229977484549646725342650945507259696145902583150348445912503960304852569551027916721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) = N3.frac (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) / (13 : Rat)) = N3.frac (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((932526561020639859210368981396956811434160565870377711285756002808940722436574198977315839028840906889713982236300758963259376612190903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanH0) - ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) / (13 : Rat))) = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((932526561020639859210368981396956811434160565870377711285756002808940722436574198977315839028840906889713982236300758963259376612190903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (178000425367126201957623417544120961677690397396814773874594159242391860373781946752741786953523617790078331274209371612095506576644122310828931 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14655620682226367899265273830799774053317182965994340973471159508436529020905010007599059906889099309475786505169535540102289564036046950082485378419837408765979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanH0) + ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) / (13 : Rat))) = N3.frac (14655620682226367899265273830799774053317182965994340973471159508436529020905010007599059906889099309475786505169535540102289564036046950082485378419837408765979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26133836253 : Int) * 1099511627776 - (104535345011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G029082P01AtanUp - q11EdgeS002G029082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14655620682226367899265273830799774053317182965994340973471159508436529020905010007599059906889099309475786505169535540102289564036046950082485378419837408765979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanH0) + ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P01AtanUp - q11EdgeS002G029082P01AtanDown)) = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082P01AtanSeries.lo = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2168130d1fac2eb1
  have hBridge52 : q11EdgeS002G029082P01AtanSeries.hi = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d111831cf50eca8c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanH0) - ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) / (13 : Rat))) = q11EdgeS002G029082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanH0) + ((q11EdgeS002G029082P01AtanDown * q11EdgeS002G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P01AtanUp - q11EdgeS002G029082P01AtanDown)) = q11EdgeS002G029082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03196433aed10431 : q11EdgeS002G029082P01AtanShifted.lo = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e4ed37283d3b6c3 : q11EdgeS002G029082P01AtanShifted.hi = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanShifted_exact : atanS q11EdgeS002G029082P01AtanReduced = q11EdgeS002G029082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P01AtanReduced q11EdgeS002G029082P01AtanRatio q11EdgeS002G029082P01AtanIndex q11EdgeS002G029082P01AtanSeries q11EdgeS002G029082P01AtanShifted
    q11EdgeS002G029082P01AtanIndex_exact q11EdgeS002G029082P01AtanRatio_exact q11EdgeS002G029082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01AtanSeries.lo = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2168130d1fac2eb1
  have hBridge5 : q11EdgeS002G029082P01AtanSeries.hi = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d111831cf50eca8c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082P01AtanSeries.lo) = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082P01AtanSeries.hi) = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082P01AtanShifted.lo = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03196433aed10431
  have hBridge17 : q11EdgeS002G029082P01AtanShifted.hi = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e4ed37283d3b6c3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082P01AtanSeries.lo) = q11EdgeS002G029082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082P01AtanSeries.hi) = q11EdgeS002G029082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_53263e52e54023d6 : q11EdgeS002G029082P01AtanPositive.lo = N3.frac (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89b0ba9f267f329d : q11EdgeS002G029082P01AtanPositive.hi = N3.frac (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P01AtanPositive_exact : atanP q11EdgeS002G029082P01AtanMagnitude = q11EdgeS002G029082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P01AtanMagnitude q11EdgeS002G029082P01AtanReduced q11EdgeS002G029082P01AtanShifted q11EdgeS002G029082P01AtanPositive
    q11EdgeS002G029082P01AtanReduced_exact q11EdgeS002G029082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01AtanMagnitude = N3.frac (19801542800055387143) (1882618660937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt7 : (1 : Int) * 1882618660937500000 < (19801542800055387143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17918924139117887142 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P01AtanShifted.lo = N3.frac (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03196433aed10431
  have hBridge24 : q11EdgeS002G029082P01AtanShifted.hi = N3.frac (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e4ed37283d3b6c3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14655620682366987062714257700862358100533216142236786576807503133926979746151334877574196249247418497888281501010429944214653325364372404146958919231459249743899 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P01AtanShifted.hi) = N3.frac (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14655620682225134356317479646220207723033602207729914579017199582053578083381460232006669597998102808892198586498250297266559293090775128221909234652223364274149 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P01AtanShifted.lo) = N3.frac (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P01AtanPositive.lo = N3.frac (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53263e52e54023d6
  have hBridge46 : q11EdgeS002G029082P01AtanPositive.hi = N3.frac (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89b0ba9f267f329d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P01AtanShifted.hi) = q11EdgeS002G029082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P01AtanShifted.lo) = q11EdgeS002G029082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P01AtanValue_exact : atanI q11EdgeS002G029082P01AtanArgument = q11EdgeS002G029082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P01AtanArgument q11EdgeS002G029082P01AtanMagnitude q11EdgeS002G029082P01AtanPositive q11EdgeS002G029082P01AtanValue
    q11EdgeS002G029082P01AtanMagnitude_exact q11EdgeS002G029082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01AtanArgument = N3.frac (19801542800055387143) (1882618660937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1882618660937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882618660937499999 rfl
  have hInt7 : (0 : Int) * 1882618660937500000 ≤ (19801542800055387143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19801542800055387143 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P01AtanPositive.lo = N3.frac (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53263e52e54023d6
  have hBridge10 : q11EdgeS002G029082P01AtanPositive.hi = N3.frac (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89b0ba9f267f329d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622886753433 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1450000610873068074311017746189558536563476665414229676475806767016873649451684413407814698898766463210238485605227824690057193424917655397734542396189456320112748749737951232 rfl
  have hInt13 : (4352740814976786674990064579362173508132918420424996407448385034099649091806649061647091286714671178757413003806396829968039546450322494746952696396465724696313656462298343057 : Int) * 1099511627776 < ((1622886753433 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1498996987780566136383864851682425539668496153865967392369690426500933287729286893086523327277640591966995328125291043282146632997270495204009128109079382079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P01AtanPositive.lo) = N3.frac (1622886753433) 1099511627776 := root129_rdn_cert (1622886753433 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622886753435 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1475869897685878522120947118154334646418264311856179887327176791352631020747027529829299320299187187827451474265056909983200008676420773500707087096803223225878453218101428223 rfl
  have hInt17 : (4352740814979492300660876043312208768600982027416638890043257658203401030496554393485032621114651423034713545913905826893784076425072449238582393899610064754089029783086405999 : Int) * 1099511627776 ≤ (1622886753435 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1473127700967755688573935479717649429813708507424017181518320402165175916433943776665038705877219867349782339465461957989003817745767377101036583408465615174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G029082P01AtanPositive.hi) = N3.frac (1622886753435) 1099511627776 := root129_rup_cert (1622886753435 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P01AtanValue.lo = N3.frac (1622886753433) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082P01AtanValue.hi = N3.frac (1622886753435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622886753433 : Int) * 1099511627776 = (1622886753433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P01AtanPositive.lo) = q11EdgeS002G029082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622886753435 : Int) * 1099511627776 = (1622886753435 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P01AtanPositive.hi) = q11EdgeS002G029082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P01 : EV := ⟨⟨((-42986075227 : Rat) / 137438953472), ((-85972150453 : Rat) / 274877906944)⟩, ⟨((1548835158675 : Rat) / 2199023255552), ((1548835158677 : Rat) / 2199023255552)⟩, ⟨((1622886753433 : Rat) / 1099511627776), ((1622886753435 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082P01AtU_exact : edge q11EdgeS002G029082P01U q11EdgeS002G029082Y = q11EdgeS002G029082P01 := by
  refine q11Edge082_exact q11EdgeS002G029082P01U q11EdgeS002G029082Y q11EdgeS002G029082P01LogArgument q11EdgeS002G029082P01AtanArgument q11EdgeS002G029082P01LogValue q11EdgeS002G029082P01AtanValue q11EdgeS002G029082P01
    q11EdgeS002G029082P01LogArgument_exact q11EdgeS002G029082P01AtanArgument_exact q11EdgeS002G029082P01LogValue_exact q11EdgeS002G029082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P01U = N3.frac (19801542800055387143) (9834832587480222500) := rfl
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
  have hInt18 : (0 : Int) * 9834832587480222500 ≤ (19801542800055387143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19801542800055387143 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P01LogValue.lo = N3.frac (1548835158675) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082P01LogValue.hi = N3.frac (1548835158677) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1548835158675 : Int) * (2199023255552 : Int) = (1548835158675 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) = N3.frac (1548835158675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1548835158677 : Int) * (2199023255552 : Int) = (1548835158677 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) = N3.frac (1548835158677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P01AtanValue.lo = N3.frac (1622886753433) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082P01AtanValue.hi = N3.frac (1622886753435) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1548835158675 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-650188096877 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) - (1 : Rat)) = N3.frac (-650188096877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19801542800055387143 : Int) * (-650188096877 : Int) * (21627025574329658718363320320000 : Int) = (-12874727428396473896698624252411 : Int) * 9834832587480222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) - (1 : Rat))) = N3.frac (-12874727428396473896698624252411) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1622886753433 : Int) * (540675639358241467959083008 : Int) = (152763844330062059556171875 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.lo) = N3.frac (152763844330062059556171875) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12874727428396473896698624252411 : Int) * 540675639358241467959083008 + (152763844330062059556171875 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (-6764173655193991514451749252411 : Int) * 21627025574329658718363320320000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.lo)) = N3.frac (-6764173655193991514451749252411) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1548835158677 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-650188096875 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) - (1 : Rat)) = N3.frac (-650188096875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9834832587480222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34603240918927453949381312512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19801542800055387143 : Int) * (-650188096875 : Int) * (34603240918927453949381312512 : Int) = (-20599563885370993297757621565 : Int) * 9834832587480222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) - (1 : Rat))) = N3.frac (-20599563885370993297757621565) (34603240918927453949381312512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1622886753435 : Int) * (540675639358241467959083008 : Int) = (152763844330250321422265625 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.hi) = N3.frac (152763844330250321422265625) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34603240918927453949381312512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34603240918927453949381312512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20599563885370993297757621565 : Int) * 540675639358241467959083008 + (152763844330250321422265625 : Int) * 34603240918927453949381312512) * (34603240918927453949381312512 : Int) = (-10822677848234972726732621565 : Int) * 34603240918927453949381312512 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.hi)) = N3.frac (-10822677848234972726732621565) (34603240918927453949381312512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-343888601816 : Int) * 21627025574329658718363320320000 ≤ (-6764173655193991514451749252411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13219351008842500015131998552064 rfl
  have hInt80 : (-6764173655193991514451749252411 : Int) * 1099511627776 < ((-343888601816 : Int)+1) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8407674565487158703231321767935 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.lo))) = N3.frac (-343888601816) 1099511627776 := root129_rdn_cert (-343888601816 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34603240918927453949381312512 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-343888601812 : Int)-1) * 34603240918927453949381312512 < (-10822677848234972726732621565 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259474931934469289532194815 rfl
  have hInt84 : (-10822677848234972726732621565 : Int) * 1099511627776 ≤ (-343888601812 : Int) * 34603240918927453949381312512 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34343765986992984659849117696 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.hi))) = N3.frac (-343888601812) 1099511627776 := root129_rup_cert (-343888601812 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P01.g.lo = N3.frac (-42986075227) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-343888601816 : Int) * 137438953472 = (-42986075227 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.lo))) = q11EdgeS002G029082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P01.g.hi = N3.frac (-85972150453) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-343888601812 : Int) * 274877906944 = (-85972150453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P01AtanValue.hi))) = q11EdgeS002G029082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P01.l.lo = N3.frac (1548835158675) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1548835158675 : Int) * 2199023255552 = (1548835158675 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.lo) = q11EdgeS002G029082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P01.l.hi = N3.frac (1548835158677) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1548835158677 : Int) * 2199023255552 = (1548835158677 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P01LogValue.hi) = q11EdgeS002G029082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P01.a.lo = N3.frac (1622886753433) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1622886753433 : Int) * 1099511627776 = (1622886753433 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082P01AtanValue.lo = q11EdgeS002G029082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P01.a.hi = N3.frac (1622886753435) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1622886753435 : Int) * 1099511627776 = (1622886753435 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082P01AtanValue.hi = q11EdgeS002G029082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P01_exact : edge (q11EdgeS002G029082X - pinnedEdge 1) q11EdgeS002G029082Y = q11EdgeS002G029082P01 := by
  rw [q11EdgeS002G029082P01U_exact]
  exact q11EdgeS002G029082P01AtU_exact

end Li2Lean.P0.Q11Data
end
