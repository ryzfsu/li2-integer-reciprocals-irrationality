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
def q11EdgeS002G029082F04U : Rat := ((135492703328042943661 : Rat) / 19669665174960445000)
def q11EdgeS002G029082F04LogArgument : Rat := ((18372449667231099803376899876774020082921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082F04AtanArgument : Rat := ((135492703328042943661 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082F04U_exact : q11EdgeS002G029082X + frequencyEdge 4 = q11EdgeS002G029082F04U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 2 + (9 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (135492703328042943661 : Int) * 19669665174960445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G029082X + frequencyEdge 4) = N3.frac (135492703328042943661) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082F04U = N3.frac (135492703328042943661) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (135492703328042943661 : Int) * 19669665174960445000 = (135492703328042943661 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X + frequencyEdge 4) = q11EdgeS002G029082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082F04LogArgument_exact : q11EdgeS002G029082F04U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082F04LogArgument := by
  have hBridge1 : q11EdgeS002G029082F04U = N3.frac (135492703328042943661) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135492703328042943661 : Int) * (135492703328042943661 : Int) * (386895728095051713413007314598025000000 : Int) = (18358272655141059381023384251774020082921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082F04U * q11EdgeS002G029082F04U) = N3.frac (18358272655141059381023384251774020082921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04U ^ 2) = (q11EdgeS002G029082F04U * q11EdgeS002G029082F04U) := pow_two q11EdgeS002G029082F04U
  have hBridge8 : (q11EdgeS002G029082F04U ^ 2) = N3.frac (18358272655141059381023384251774020082921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((18358272655141059381023384251774020082921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (18372449667231099803376899876774020082921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082F04U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (18372449667231099803376899876774020082921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082F04LogArgument = N3.frac (18372449667231099803376899876774020082921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18372449667231099803376899876774020082921 : Int) * 386895728095051713413007314598025000000 = (18372449667231099803376899876774020082921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082F04U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082F04AtanArgument_exact : q11EdgeS002G029082F04U / q11EdgeS002G029082Y = q11EdgeS002G029082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G029082F04U = N3.frac (135492703328042943661) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135492703328042943661 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (135492703328042943661 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082F04U / q11EdgeS002G029082Y) = N3.frac (135492703328042943661) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082F04AtanArgument = N3.frac (135492703328042943661) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135492703328042943661 : Int) * 3765237321875000000 = (135492703328042943661 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082F04U / q11EdgeS002G029082Y) = q11EdgeS002G029082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082F04LogK : Int := 6
def q11EdgeS002G029082F04LogDown : Rat := ((815817438529 : Rat) / 1099511627776)
def q11EdgeS002G029082F04LogUp : Rat := ((407908719265 : Rat) / 549755813888)
def q11EdgeS002G029082F04LogY : Rat := ((-283694189247 : Rat) / 1915329066305)
theorem q11EdgeS002G029082F04LogK_exact : logRed q11EdgeS002G029082F04LogArgument = q11EdgeS002G029082F04LogK := by
  have hBridge1 : q11EdgeS002G029082F04LogArgument = N3.frac (18372449667231099803376899876774020082921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (76771157638448428378376565439320315481 : Int) * 18372449667231099803376899876774020082921 + (-3645618514714992788750558166977768782540 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082F04LogArgument.num = (18372449667231099803376899876774020082921 : Int) ∧ q11EdgeS002G029082F04LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (76771157638448428378376565439320315481) (-3645618514714992788750558166977768782540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18372449667231099803376899876774020082921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18372449667231099803376899876774020082921 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18372449667231099803376899876774020082921 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12380663299041654829216234067136800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18372449667231099803376899876774020082921 : Int) * 1 * (12380663299041654829216234067136800000000 : Int) = (18372449667231099803376899876774020082921 : Int) * 386895728095051713413007314598025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082F04LogArgument / pow2z (5 : Int)) = N3.frac (18372449667231099803376899876774020082921) (12380663299041654829216234067136800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (12380663299041654829216234067136800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12380663299041654829216234067136799999999 rfl
  have hInt41 : (4 : Int) * 12380663299041654829216234067136800000000 < (18372449667231099803376899876774020082921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5594695805526680093265763361774860248762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 128 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G029082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18372449667231099803376899876774020082921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G029082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G029082F04LogDown_exact : rdn (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK) = q11EdgeS002G029082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogArgument = N3.frac (18372449667231099803376899876774020082921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24761326598083309658432468134273600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18372449667231099803376899876774020082921 : Int) * 1 * (24761326598083309658432468134273600000000 : Int) = (18372449667231099803376899876774020082921 : Int) * 386895728095051713413007314598025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK) = N3.frac (18372449667231099803376899876774020082921) (24761326598083309658432468134273600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24761326598083309658432468134273600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815817438529 : Int) * 24761326598083309658432468134273600000000 ≤ (18372449667231099803376899876774020082921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21572905092546666517872651012248806813696 rfl
  have hInt18 : (18372449667231099803376899876774020082921 : Int) * 1099511627776 < ((815817438529 : Int)+1) * 24761326598083309658432468134273600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3188421505536643140559817122024793186303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK)) = N3.frac (815817438529) 1099511627776 := root129_rdn_cert (815817438529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F04LogDown = N3.frac (815817438529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815817438529 : Int) * 1099511627776 = (815817438529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK)) = q11EdgeS002G029082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F04LogUp_exact : rup (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK) = q11EdgeS002G029082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogArgument = N3.frac (18372449667231099803376899876774020082921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24761326598083309658432468134273600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18372449667231099803376899876774020082921 : Int) * 1 * (24761326598083309658432468134273600000000 : Int) = (18372449667231099803376899876774020082921 : Int) * 386895728095051713413007314598025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK) = N3.frac (18372449667231099803376899876774020082921) (24761326598083309658432468134273600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24761326598083309658432468134273600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815817438530 : Int)-1) * 24761326598083309658432468134273600000000 < (18372449667231099803376899876774020082921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21572905092546666517872651012248806813695 rfl
  have hInt18 : (18372449667231099803376899876774020082921 : Int) * 1099511627776 ≤ (815817438530 : Int) * 24761326598083309658432468134273600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3188421505536643140559817122024793186304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK)) = N3.frac (815817438530) 1099511627776 := root129_rup_cert (815817438530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F04LogUp = N3.frac (407908719265) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815817438530 : Int) * 549755813888 = (407908719265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082F04LogArgument / pow2z q11EdgeS002G029082F04LogK)) = q11EdgeS002G029082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F04LogY_exact : logCoordinate q11EdgeS002G029082F04LogDown = q11EdgeS002G029082F04LogY := by
  have hBridge1 : q11EdgeS002G029082F04LogDown = N3.frac (815817438529) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815817438529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283694189247 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082F04LogDown - (1 : Rat)) = N3.frac (-283694189247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815817438529 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915329066305 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082F04LogDown + (1 : Rat)) = N3.frac (1915329066305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283694189247 : Int) * 1099511627776 * (1915329066305 : Int) = (-283694189247 : Int) * 1099511627776 * (1915329066305 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082F04LogDown - (1 : Rat)) / (q11EdgeS002G029082F04LogDown + (1 : Rat))) = N3.frac (-283694189247) (1915329066305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082F04LogDown = ((q11EdgeS002G029082F04LogDown - (1 : Rat)) / (q11EdgeS002G029082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082F04LogDown = N3.frac (-283694189247) (1915329066305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt23 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283694189247 : Int) * 1915329066305 = (-283694189247 : Int) * 1915329066305 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082F04LogDown = q11EdgeS002G029082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082F04LogH0 : Rat := ((7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524 : Rat) / 7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875)
def q11EdgeS002G029082F04LogH1 : Rat := ((2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883 : Rat) / 5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625)
def q11EdgeS002G029082F04LogH2 : Rat := ((110344918679675768430165458258372227813608418935679412684706237270307868704 : Rat) / 543066585238495972031316543782046459432329407177241301489190593405455796875)
def q11EdgeS002G029082F04LogH3 : Rat := ((150606995768025007375311588328359826104779027917367 : Rat) / 1036249473220819499661891287458784271837609352098125)
def q11EdgeS002G029082F04LogH4 : Rat := ((41077681291673227803726356 : Rat) / 363180057791045525548949475)
def q11EdgeS002G029082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F04LogP1 : Rat := ((80482393012512650427009 : Rat) / 3668485432232783086353025)
def q11EdgeS002G029082F04LogP2 : Rat := ((6477415585020545098432878725782528510036686081 : Rat) / 13457785366504149346258328408555639893994926650625)
def q11EdgeS002G029082F04LogP3 : Rat := ((521317906818998060572120704899712794003364880767454089633679936761729 : Rat) / 49369689567135997457392413071095132675666309743385572862653690309586890625)
def q11EdgeS002G029082F04LogP4 : Rat := ((41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561 : Rat) / 181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625)
def q11EdgeS002G029082F04LogP5 : Rat := ((3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049 : Rat) / 664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625)
def q11EdgeS002G029082F04LogP6 : Rat := ((271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441 : Rat) / 2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625)
theorem q11EdgeS002G029082F04LogH6_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 6 0 = q11EdgeS002G029082F04LogH6 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082F04LogH5_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 5 1 = q11EdgeS002G029082F04LogH5 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80482393012512650427009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3668485432232783086353025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH6)) = q11EdgeS002G029082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 5 0 q11EdgeS002G029082F04LogH6 q11EdgeS002G029082F04LogH5 q11EdgeS002G029082F04LogH6_exact hBridge32
theorem q11EdgeS002G029082F04LogH4_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 4 2 = q11EdgeS002G029082F04LogH4 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH4 = N3.frac (41077681291673227803726356) (363180057791045525548949475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40353339754560613949883275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80482393012512650427009 : Int) * (1 : Int) * (40353339754560613949883275 : Int) = (80482393012512650427009 : Int) * 3668485432232783086353025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH5) = N3.frac (80482393012512650427009) (40353339754560613949883275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40353339754560613949883275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363180057791045525548949475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40353339754560613949883275 + (80482393012512650427009 : Int) * 9) * (363180057791045525548949475 : Int) = (41077681291673227803726356 : Int) * 9 * 40353339754560613949883275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH5)) = N3.frac (41077681291673227803726356) (363180057791045525548949475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363180057791045525548949475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363180057791045525548949475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41077681291673227803726356 : Int) * 363180057791045525548949475 = (41077681291673227803726356 : Int) * 363180057791045525548949475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH5)) = q11EdgeS002G029082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 4 1 q11EdgeS002G029082F04LogH5 q11EdgeS002G029082F04LogH4 q11EdgeS002G029082F04LogH5_exact hBridge32
theorem q11EdgeS002G029082F04LogH3_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 3 3 = q11EdgeS002G029082F04LogH3 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH3 = N3.frac (150606995768025007375311588328359826104779027917367) (1036249473220819499661891287458784271837609352098125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F04LogH4 = N3.frac (41077681291673227803726356) (363180057791045525548949475) := rfl
  have hInt19 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363180057791045525548949475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148035639031545642808841612494112038833944193156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80482393012512650427009 : Int) * (41077681291673227803726356 : Int) * (148035639031545642808841612494112038833944193156875 : Int) = (367336676639909223781425119178255324404976394356 : Int) * 3668485432232783086353025 * 363180057791045525548949475 := rfl
  have hBridge23 : ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH4) = N3.frac (367336676639909223781425119178255324404976394356) (148035639031545642808841612494112038833944193156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148035639031545642808841612494112038833944193156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1036249473220819499661891287458784271837609352098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148035639031545642808841612494112038833944193156875 + (367336676639909223781425119178255324404976394356 : Int) * 7) * (1036249473220819499661891287458784271837609352098125 : Int) = (150606995768025007375311588328359826104779027917367 : Int) * 7 * 148035639031545642808841612494112038833944193156875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH4)) = N3.frac (150606995768025007375311588328359826104779027917367) (1036249473220819499661891287458784271837609352098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1036249473220819499661891287458784271837609352098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1036249473220819499661891287458784271837609352098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150606995768025007375311588328359826104779027917367 : Int) * 1036249473220819499661891287458784271837609352098125 = (150606995768025007375311588328359826104779027917367 : Int) * 1036249473220819499661891287458784271837609352098125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH4)) = q11EdgeS002G029082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 3 2 q11EdgeS002G029082F04LogH4 q11EdgeS002G029082F04LogH3 q11EdgeS002G029082F04LogH4_exact hBridge32
theorem q11EdgeS002G029082F04LogH2_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 2 4 = q11EdgeS002G029082F04LogH2 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH2 = N3.frac (110344918679675768430165458258372227813608418935679412684706237270307868704) (543066585238495972031316543782046459432329407177241301489190593405455796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F04LogH3 = N3.frac (150606995768025007375311588328359826104779027917367) (1036249473220819499661891287458784271837609352098125) := rfl
  have hInt19 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1036249473220819499661891287458784271837609352098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80482393012512650427009 : Int) * (150606995768025007375311588328359826104779027917367 : Int) * (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) = (1731601631976574023902149501962935927142537500231152386868118589216709329 : Int) * 3668485432232783086353025 * 1036249473220819499661891287458784271837609352098125 := rfl
  have hBridge23 : ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH3) = N3.frac (1731601631976574023902149501962935927142537500231152386868118589216709329) (543066585238495972031316543782046459432329407177241301489190593405455796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 543066585238495972031316543782046459432329407177241301489190593405455796875 + (1731601631976574023902149501962935927142537500231152386868118589216709329 : Int) * 5) * (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) = (110344918679675768430165458258372227813608418935679412684706237270307868704 : Int) * 5 * 543066585238495972031316543782046459432329407177241301489190593405455796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH3)) = N3.frac (110344918679675768430165458258372227813608418935679412684706237270307868704) (543066585238495972031316543782046459432329407177241301489190593405455796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110344918679675768430165458258372227813608418935679412684706237270307868704 : Int) * 543066585238495972031316543782046459432329407177241301489190593405455796875 = (110344918679675768430165458258372227813608418935679412684706237270307868704 : Int) * 543066585238495972031316543782046459432329407177241301489190593405455796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH3)) = q11EdgeS002G029082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 2 3 q11EdgeS002G029082F04LogH3 q11EdgeS002G029082F04LogH2 q11EdgeS002G029082F04LogH3_exact hBridge32
theorem q11EdgeS002G029082F04LogH1_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 1 5 = q11EdgeS002G029082F04LogH1 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH1 = N3.frac (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883) (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F04LogH2 = N3.frac (110344918679675768430165458258372227813608418935679412684706237270307868704) (543066585238495972031316543782046459432329407177241301489190593405455796875) := rfl
  have hInt19 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543066585238495972031316543782046459432329407177241301489190593405455796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1992231856679825434794579408266867213805473829145594355374182465475405652589203383870112688941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80482393012512650427009 : Int) * (110344918679675768430165458258372227813608418935679412684706237270307868704 : Int) * (1992231856679825434794579408266867213805473829145594355374182465475405652589203383870112688941796875 : Int) = (8880823112111413701209087850912789202053506942691206223356358841974984950891772095895998307426336 : Int) * 3668485432232783086353025 * 543066585238495972031316543782046459432329407177241301489190593405455796875 := rfl
  have hBridge23 : ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH2) = N3.frac (8880823112111413701209087850912789202053506942691206223356358841974984950891772095895998307426336) (1992231856679825434794579408266867213805473829145594355374182465475405652589203383870112688941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1992231856679825434794579408266867213805473829145594355374182465475405652589203383870112688941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1992231856679825434794579408266867213805473829145594355374182465475405652589203383870112688941796875 + (8880823112111413701209087850912789202053506942691206223356358841974984950891772095895998307426336 : Int) * 3) * (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 : Int) = (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883 : Int) * 3 * 1992231856679825434794579408266867213805473829145594355374182465475405652589203383870112688941796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH2)) = N3.frac (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883) (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883 : Int) * 5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 = (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883 : Int) * 5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH2)) = q11EdgeS002G029082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 1 4 q11EdgeS002G029082F04LogH2 q11EdgeS002G029082F04LogH1 q11EdgeS002G029082F04LogH2_exact hBridge32
theorem q11EdgeS002G029082F04LogH0_exact : hsum (q11EdgeS002G029082F04LogY ^ 2) 0 6 = q11EdgeS002G029082F04LogH0 := by
  have hBridge1 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt2 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge6 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge8 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F04LogH0 = N3.frac (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524) (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F04LogH1 = N3.frac (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883) (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625) := rfl
  have hInt19 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80482393012512650427009 : Int) * (2018874326016159675898206671819605581411634349973667974044251542001330607441878700157800683864075883 : Int) * (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) = (54161278983101385361298568267689848088641857010716177266913946905845962818916920776027693841698666800020720104511709574649 : Int) * 3668485432232783086353025 * 5976695570039476304383738224800601641416421487436783066122547396426216957767610151610338066825390625 := rfl
  have hBridge23 : ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH1) = N3.frac (54161278983101385361298568267689848088641857010716177266913946905845962818916920776027693841698666800020720104511709574649) (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 + (54161278983101385361298568267689848088641857010716177266913946905845962818916920776027693841698666800020720104511709574649 : Int) * 1) * (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) = (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524 : Int) * 1 * 7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH1)) = N3.frac (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524) (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524 : Int) * 7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 = (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524 : Int) * 7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F04LogY ^ 2) * q11EdgeS002G029082F04LogH1)) = q11EdgeS002G029082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 0 5 q11EdgeS002G029082F04LogH1 q11EdgeS002G029082F04LogH0 q11EdgeS002G029082F04LogH1_exact hBridge32
theorem q11EdgeS002G029082F04LogP0_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F04LogP0 := by
  have hBridge1 : q11EdgeS002G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082F04LogP1_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F04LogP1 := by
  have hBridge1 : q11EdgeS002G029082F04LogP1 = N3.frac (80482393012512650427009) (3668485432232783086353025) := rfl
  have hBridge2 : q11EdgeS002G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt4 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge8 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge10 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80482393012512650427009 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1 * 3668485432232783086353025 := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogP0 * (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80482393012512650427009 : Int) * 3668485432232783086353025 = (80482393012512650427009 : Int) * 3668485432232783086353025 := rfl
  have hBridge19 : (q11EdgeS002G029082F04LogP0 * (q11EdgeS002G029082F04LogY ^ 2)) = q11EdgeS002G029082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 0 q11EdgeS002G029082F04LogP0 q11EdgeS002G029082F04LogP1 q11EdgeS002G029082F04LogP0_exact hBridge19
theorem q11EdgeS002G029082F04LogP2_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F04LogP2 := by
  have hBridge1 : q11EdgeS002G029082F04LogP2 = N3.frac (6477415585020545098432878725782528510036686081) (13457785366504149346258328408555639893994926650625) := rfl
  have hBridge2 : q11EdgeS002G029082F04LogP1 = N3.frac (80482393012512650427009) (3668485432232783086353025) := rfl
  have hBridge3 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt4 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge8 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge10 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge9.trans hBridge8
  have hInt11 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13457785366504149346258328408555639893994926650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80482393012512650427009 : Int) * (80482393012512650427009 : Int) * (13457785366504149346258328408555639893994926650625 : Int) = (6477415585020545098432878725782528510036686081 : Int) * 3668485432232783086353025 * 3668485432232783086353025 := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogP1 * (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (6477415585020545098432878725782528510036686081) (13457785366504149346258328408555639893994926650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13457785366504149346258328408555639893994926650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13457785366504149346258328408555639893994926650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6477415585020545098432878725782528510036686081 : Int) * 13457785366504149346258328408555639893994926650625 = (6477415585020545098432878725782528510036686081 : Int) * 13457785366504149346258328408555639893994926650625 := rfl
  have hBridge19 : (q11EdgeS002G029082F04LogP1 * (q11EdgeS002G029082F04LogY ^ 2)) = q11EdgeS002G029082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 1 q11EdgeS002G029082F04LogP1 q11EdgeS002G029082F04LogP2 q11EdgeS002G029082F04LogP1_exact hBridge19
theorem q11EdgeS002G029082F04LogP3_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F04LogP3 := by
  have hBridge1 : q11EdgeS002G029082F04LogP3 = N3.frac (521317906818998060572120704899712794003364880767454089633679936761729) (49369689567135997457392413071095132675666309743385572862653690309586890625) := rfl
  have hBridge2 : q11EdgeS002G029082F04LogP2 = N3.frac (6477415585020545098432878725782528510036686081) (13457785366504149346258328408555639893994926650625) := rfl
  have hBridge3 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt4 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge8 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge10 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge9.trans hBridge8
  have hInt11 : (13457785366504149346258328408555639893994926650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49369689567135997457392413071095132675666309743385572862653690309586890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6477415585020545098432878725782528510036686081 : Int) * (80482393012512650427009 : Int) * (49369689567135997457392413071095132675666309743385572862653690309586890625 : Int) = (521317906818998060572120704899712794003364880767454089633679936761729 : Int) * 13457785366504149346258328408555639893994926650625 * 3668485432232783086353025 := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogP2 * (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (521317906818998060572120704899712794003364880767454089633679936761729) (49369689567135997457392413071095132675666309743385572862653690309586890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49369689567135997457392413071095132675666309743385572862653690309586890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49369689567135997457392413071095132675666309743385572862653690309586890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521317906818998060572120704899712794003364880767454089633679936761729 : Int) * 49369689567135997457392413071095132675666309743385572862653690309586890625 = (521317906818998060572120704899712794003364880767454089633679936761729 : Int) * 49369689567135997457392413071095132675666309743385572862653690309586890625 := rfl
  have hBridge19 : (q11EdgeS002G029082F04LogP2 * (q11EdgeS002G029082F04LogY ^ 2)) = q11EdgeS002G029082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 2 q11EdgeS002G029082F04LogP2 q11EdgeS002G029082F04LogP3 q11EdgeS002G029082F04LogP2_exact hBridge19
theorem q11EdgeS002G029082F04LogP4_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F04LogP4 := by
  have hBridge1 : q11EdgeS002G029082F04LogP4 = N3.frac (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561) (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625) := rfl
  have hBridge2 : q11EdgeS002G029082F04LogP3 = N3.frac (521317906818998060572120704899712794003364880767454089633679936761729) (49369689567135997457392413071095132675666309743385572862653690309586890625) := rfl
  have hBridge3 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt4 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge8 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge10 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge9.trans hBridge8
  have hInt11 : (49369689567135997457392413071095132675666309743385572862653690309586890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521317906818998060572120704899712794003364880767454089633679936761729 : Int) * (80482393012512650427009 : Int) * (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 : Int) = (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561 : Int) * 49369689567135997457392413071095132675666309743385572862653690309586890625 * 3668485432232783086353025 := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogP3 * (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561) (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561 : Int) * 181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 = (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561 : Int) * 181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 := rfl
  have hBridge19 : (q11EdgeS002G029082F04LogP3 * (q11EdgeS002G029082F04LogY ^ 2)) = q11EdgeS002G029082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 3 q11EdgeS002G029082F04LogP3 q11EdgeS002G029082F04LogP4 q11EdgeS002G029082F04LogP3_exact hBridge19
theorem q11EdgeS002G029082F04LogP5_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F04LogP5 := by
  have hBridge1 : q11EdgeS002G029082F04LogP5 = N3.frac (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049) (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625) := rfl
  have hBridge2 : q11EdgeS002G029082F04LogP4 = N3.frac (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561) (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625) := rfl
  have hBridge3 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt4 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge8 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge10 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge9.trans hBridge8
  have hInt11 : (181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41956912661067050506569397570666999659110937026732045681272773492957289358606684488539138561 : Int) * (80482393012512650427009 : Int) * (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 : Int) = (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049 : Int) * 181111986970893221344961764387897019436861257195054032306743860497764150235382125806373880812890625 * 3668485432232783086353025 := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogP4 * (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049) (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049 : Int) * 664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 = (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049 : Int) * 664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 := rfl
  have hBridge19 : (q11EdgeS002G029082F04LogP4 * (q11EdgeS002G029082F04LogY ^ 2)) = q11EdgeS002G029082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 4 q11EdgeS002G029082F04LogP4 q11EdgeS002G029082F04LogP5 q11EdgeS002G029082F04LogP4_exact hBridge19
theorem q11EdgeS002G029082F04LogP6_exact : (q11EdgeS002G029082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F04LogP6 := by
  have hBridge1 : q11EdgeS002G029082F04LogP6 = N3.frac (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441) (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625) := rfl
  have hBridge2 : q11EdgeS002G029082F04LogP5 = N3.frac (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049) (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625) := rfl
  have hBridge3 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hInt4 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge8 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge10 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge9.trans hBridge8
  have hInt11 : (664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3376792734379666339345047285066272480967730784921219329838988936701773157935358876580780047942657461881905667794049 : Int) * (80482393012512650427009 : Int) * (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 : Int) = (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441 : Int) * 664406685805455397834157054695577462451871061933012790860549534489879537923669985818056901278687301030091007541939462890625 * 3668485432232783086353025 := rfl
  have hBridge15 : (q11EdgeS002G029082F04LogP5 * (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441) (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441 : Int) * 2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 = (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441 : Int) * 2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 := rfl
  have hBridge19 : (q11EdgeS002G029082F04LogP5 * (q11EdgeS002G029082F04LogY ^ 2)) = q11EdgeS002G029082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04LogY ^ 2) 5 q11EdgeS002G029082F04LogP5 q11EdgeS002G029082F04LogP6 q11EdgeS002G029082F04LogP5_exact hBridge19
def q11EdgeS002G029082F04LogPositive : QI := ⟨((4244612192893 : Rat) / 1099511627776), ((2122306096485 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082F04LogPositive_exact : logPos q11EdgeS002G029082F04LogArgument q11EdgeS002G029082F04LogK = q11EdgeS002G029082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082F04LogArgument q11EdgeS002G029082F04LogK q11EdgeS002G029082F04LogDown q11EdgeS002G029082F04LogUp q11EdgeS002G029082F04LogY q11EdgeS002G029082F04LogH0 q11EdgeS002G029082F04LogP6 q11EdgeS002G029082F04LogPositive
    q11EdgeS002G029082F04LogDown_exact q11EdgeS002G029082F04LogUp_exact q11EdgeS002G029082F04LogY_exact q11EdgeS002G029082F04LogH0_exact q11EdgeS002G029082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04LogDown = N3.frac (815817438529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082F04LogUp = N3.frac (407908719265) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082F04LogY = N3.frac (-283694189247) (1915329066305) := rfl
  have hBridge7 : q11EdgeS002G029082F04LogH0 = N3.frac (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524) (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875) := rfl
  have hBridge8 : q11EdgeS002G029082F04LogP6 = N3.frac (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441) (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815817438529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815817438528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915329066305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915329066304 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283694189247 : Int) * 1 < (0 : Int) * 1915329066305 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283694189246 rfl
  have hBridge16 : q11EdgeS002G029082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082F04LogY) = N3.frac (283694189247) (1915329066305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283694189247) (1915329066305))
  have hInt18 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283694189247 : Int) * (7362634822843110761537026169919041935059223538273856876732958826294520879979286764774653607907258978131021803065845801371524 : Int) * (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) = (-2088736716788205782973667390846604261393620446619940500500472372349056806284036752886062953950513264166941933760445223576413501812802428 : Int) * 1915329066305 * 7308473543860009376175727601651352086970581681263140699466044879388674917160369843998625914065560311331001082961334091796875 := rfl
  have hBridge22 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0) = N3.frac (-2088736716788205782973667390846604261393620446619940500500472372349056806284036752886062953950513264166941933760445223576413501812802428) (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2088736716788205782973667390846604261393620446619940500500472372349056806284036752886062953950513264166941933760445223576413501812802428 : Int) * (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) = (-4177473433576411565947334781693208522787240893239881001000944744698113612568073505772125907901026528333883867520890447152827003625604856 : Int) * 1 * 13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) = N3.frac (-4177473433576411565947334781693208522787240893239881001000944744698113612568073505772125907901026528333883867520890447152827003625604856) (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4668358419939693252770332785917719115370711106721105881962280452756611574661548904824887598931765242878907613828787358516202372332881700090111988355933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283694189247 : Int) * (271772359970141544581796078936019522667203719858072870574792384112219000827842890477740158708947955308334051926690941774110864518919069441 : Int) * (4668358419939693252770332785917719115370711106721105881962280452756611574661548904824887598931765242878907613828787358516202372332881700090111988355933837890625 : Int) = (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * 1915329066305 * 2437366247955376951995747980550416803053326598339129089094524335163397793095837964968604000507733652658957168338511196682772242409355346855712890625 := rfl
  have hBridge32 : ((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) = N3.frac (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927) (4668358419939693252770332785917719115370711106721105881962280452756611574661548904824887598931765242878907613828787358516202372332881700090111988355933837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915329066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283694189247 : Int) * (-283694189247 : Int) * (3668485432232783086353025 : Int) = (80482393012512650427009 : Int) * 1915329066305 * 1915329066305 := rfl
  have hBridge37 : (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) = N3.frac (80482393012512650427009) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082F04LogY ^ 2) = (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogY) := pow_two q11EdgeS002G029082F04LogY
  have hBridge39 : (q11EdgeS002G029082F04LogY ^ 2) = N3.frac (80482393012512650427009) (3668485432232783086353025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3668485432232783086353025 - (80482393012512650427009 : Int) * 1) * (3668485432232783086353025 : Int) = (3588003039220270435926016 : Int) * 1 * 3668485432232783086353025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2)) = N3.frac (3588003039220270435926016) (3668485432232783086353025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4668358419939693252770332785917719115370711106721105881962280452756611574661548904824887598931765242878907613828787358516202372332881700090111988355933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3668485432232783086353025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4565939952150336176589896339360838513987471110476735792354184521847229753271982787591080779431251477974136567745689914511957325731569232787853751091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3588003039220270435926016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * 3668485432232783086353025 * (4565939952150336176589896339360838513987471110476735792354184521847229753271982787591080779431251477974136567745689914511957325731569232787853751091200000000000 : Int) = (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * 4668358419939693252770332785917719115370711106721105881962280452756611574661548904824887598931765242878907613828787358516202372332881700090111988355933837890625 * (3588003039220270435926016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))) = N3.frac (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927) (4565939952150336176589896339360838513987471110476735792354184521847229753271982787591080779431251477974136567745689914511957325731569232787853751091200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4565939952150336176589896339360838513987471110476735792354184521847229753271982787591080779431251477974136567745689914511957325731569232787853751091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * (2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 : Int) = (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * 1 * 4565939952150336176589896339360838513987471110476735792354184521847229753271982787591080779431251477974136567745689914511957325731569232787853751091200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2)))) = N3.frac (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927) (2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G029082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G029082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407908719265 : Int) * 1099511627776 - (815817438529 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G029082F04LogUp - q11EdgeS002G029082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815817438529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815817438529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815817438529 : Int) = (1 : Int) * 1099511627776 * (815817438529 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082F04LogUp - q11EdgeS002G029082F04LogDown) / q11EdgeS002G029082F04LogDown) = N3.frac (1) (815817438529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5022533947365369794248885973296922365386218221524409371589602974031952728599181066350188857374376625771550224520258905963153058304726156066639126200320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4177473433576411565947334781693208522787240893239881001000944744698113612568073505772125907901026528333883867520890447152827003625604856 : Int) * 2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 - (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * 13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875) * (5022533947365369794248885973296922365386218221524409371589602974031952728599181066350188857374376625771550224520258905963153058304726156066639126200320000000000 : Int) = (-1498878737763030849668942226869780747188223012153983729766864552864340310110348042364312402635921687317550303977290653956922057043305268694794628351178861335409 : Int) * 13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 * 2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) = N3.frac (-1498878737763030849668942226869780747188223012153983729766864552864340310110348042364312402635921687317550303977290653956922057043305268694794628351178861335409) (5022533947365369794248885973296922365386218221524409371589602974031952728599181066350188857374376625771550224520258905963153058304726156066639126200320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5022533947365369794248885973296922365386218221524409371589602974031952728599181066350188857374376625771550224520258905963153058304726156066639126200320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1498878737763030849668942226869780747188223012153983729766864552864340310110348042364312402635921687317550303977290653956922057043305268694794628351178861335409 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5022533947365369794248885973296922365386218221524409371589602974031952728599181066350188857374376625771550224520258905963153058304726156066639126200320000000000) * (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 : Int) = (946740856031957134612556701400001464591888475367756600062713920396109173380256314272312529009985035491432025473685247471731419018427719707246511702267594746059138845043 : Int) * 5022533947365369794248885973296922365386218221524409371589602974031952728599181066350188857374376625771550224520258905963153058304726156066639126200320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogK : Rat) * L2.lo)) = N3.frac (946740856031957134612556701400001464591888475367756600062713920396109173380256314272312529009985035491432025473685247471731419018427719707246511702267594746059138845043) (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4177473433576411565947334781693208522787240893239881001000944744698113612568073505772125907901026528333883867520890447152827003625604856 : Int) * 2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 + (77100239321473142617964944288837672868436298301718496925561688286066173305963310637975510825668096425516218763584985006145265523989004097872188500927 : Int) * 13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875) * (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 : Int) = (-7494393687118948983272301996753674961586686257664320086196515831959344408258284399090369179144147198423053398525096456985740615081330501946215051602706159656651 : Int) * 13998131808876186224099201858874901168878177367576468388920144350890737068275944395254366679690166797658271416029275870458473753466796875 * 2282969976075168088294948169680419256993735555238367896177092260923614876635991393795540389715625738987068283872844957255978662865784616393926875545600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) = N3.frac (-7494393687118948983272301996753674961586686257664320086196515831959344408258284399090369179144147198423053398525096456985740615081330501946215051602706159656651) (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815817438529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7494393687118948983272301996753674961586686257664320086196515831959344408258284399090369179144147198423053398525096456985740615081330501946215051602706159656651 : Int) * 815817438529 + (1 : Int) * 25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000) * (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 : Int) = (-7494393687088166765890301079072670520476378362432031346457979741074434415942034868631448167800207613147937175135028066526483091859733790370041350892306159656651 : Int) * 25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 * 815817438529 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogUp - q11EdgeS002G029082F04LogDown) / q11EdgeS002G029082F04LogDown)) = N3.frac (-7494393687088166765890301079072670520476378362432031346457979741074434415942034868631448167800207613147937175135028066526483091859733790370041350892306159656651) (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7494393687088166765890301079072670520476378362432031346457979741074434415942034868631448167800207613147937175135028066526483091859733790370041350892306159656651 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000) * (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 : Int) = (946740856048822246747371995088450627768570147999951863474217138852095495799762109510701908182225037985868744325957283624380576245892566585008488094970035485340322182797 : Int) * 25112669736826848971244429866484611826931091107622046857948014870159763642995905331750944286871883128857751122601294529815765291523630780333195631001600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogUp - q11EdgeS002G029082F04LogDown) / q11EdgeS002G029082F04LogDown)) + ((q11EdgeS002G029082F04LogK : Rat) * L2.hi)) = N3.frac (946740856048822246747371995088450627768570147999951863474217138852095495799762109510701908182225037985868744325957283624380576245892566585008488094970035485340322182797) (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244612192893 : Int) * 245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 ≤ (946740856031957134612556701400001464591888475367756600062713920396109173380256314272312529009985035491432025473685247471731419018427719707246511702267594746059138845043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179445133444706616010528541841582687566426080361812312368149682524552247300945785283357203580586918450304636258878361663514051536378017508971961063789112674021558714368 rfl
  have hInt115 : (946740856031957134612556701400001464591888475367756600062713920396109173380256314272312529009985035491432025473685247471731419018427719707246511702267594746059138845043 : Int) * 1099511627776 < ((4244612192893 : Int)+1) * 245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65795781953993080974280343573306099805947856236059238978998900191851694525186102722023111720896315229946839547774905229218031388657439330219402520210887325978441285631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogK : Rat) * L2.lo))) = N3.frac (4244612192893) 1099511627776 := root129_rdn_cert (4244612192893 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244612192970 : Int)-1) * 245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 < (946740856048822246747371995088450627768570147999951863474217138852095495799762109510701908182225037985868744325957283624380576245892566585008488094970035485340322182797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84522459119063569651291663728339809277371516782573057589304171140632324541778555054129855468278288237285421118425355620304633620345257149573553535019828535410894569471 rfl
  have hInt119 : (946740856048822246747371995088450627768570147999951863474217138852095495799762109510701908182225037985868744325957283624380576245892566585008488094970035485340322182797 : Int) * 1099511627776 ≤ (4244612192970 : Int) * 245240915398699696984808885414888787372373936597871551347148582716403941826131888005380315301483233680251475806653266892732082925035456839191363584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160718456279636127333517221686548978095002419815298493757844411575771617284353332951250459833204945442966054688227911272427449304690199689617810048980171464589105430528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogUp - q11EdgeS002G029082F04LogDown) / q11EdgeS002G029082F04LogDown)) + ((q11EdgeS002G029082F04LogK : Rat) * L2.hi))) = N3.frac (4244612192970) 1099511627776 := root129_rup_cert (4244612192970 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082F04LogPositive.lo = N3.frac (4244612192893) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G029082F04LogPositive.hi = N3.frac (2122306096485) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244612192893 : Int) * 1099511627776 = (4244612192893 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogK : Rat) * L2.lo))) = q11EdgeS002G029082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244612192970 : Int) * 549755813888 = (2122306096485 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082F04LogY * q11EdgeS002G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F04LogY) * q11EdgeS002G029082F04LogP6) / ((1 : Rat) - (q11EdgeS002G029082F04LogY ^ 2))))) + ((q11EdgeS002G029082F04LogUp - q11EdgeS002G029082F04LogDown) / q11EdgeS002G029082F04LogDown)) + ((q11EdgeS002G029082F04LogK : Rat) * L2.hi))) = q11EdgeS002G029082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082F04LogValue : QI := ⟨((4244612192893 : Rat) / 1099511627776), ((2122306096485 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082F04LogValue_exact : logI q11EdgeS002G029082F04LogArgument = q11EdgeS002G029082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082F04LogArgument q11EdgeS002G029082F04LogK q11EdgeS002G029082F04LogPositive q11EdgeS002G029082F04LogValue q11EdgeS002G029082F04LogK_exact q11EdgeS002G029082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04LogArgument = N3.frac (18372449667231099803376899876774020082921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (18372449667231099803376899876774020082921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18372449667231099803376899876774020082920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F04LogPositive.lo = N3.frac (4244612192893) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082F04LogPositive.hi = N3.frac (2122306096485) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G029082F04LogValue.lo = N3.frac (4244612192893) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082F04LogValue.hi = N3.frac (2122306096485) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244612192893 : Int) * 1099511627776 = (4244612192893 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082F04LogPositive.lo = q11EdgeS002G029082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2122306096485 : Int) * 549755813888 = (2122306096485 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G029082F04LogPositive.hi = q11EdgeS002G029082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082F04AtanMagnitude : Rat := ((135492703328042943661 : Rat) / 3765237321875000000)
def q11EdgeS002G029082F04AtanReduced : Rat := ((3765237321875000000 : Rat) / 135492703328042943661)
def q11EdgeS002G029082F04AtanRatio : Rat := ((3765237321875000000 : Rat) / 135492703328042943661)
def q11EdgeS002G029082F04AtanDown : Rat := ((7638644213 : Rat) / 274877906944)
def q11EdgeS002G029082F04AtanUp : Rat := ((30554576853 : Rat) / 1099511627776)
def q11EdgeS002G029082F04AtanIndex : Nat := 0
theorem q11EdgeS002G029082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082F04AtanArgument = q11EdgeS002G029082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082F04AtanArgument = N3.frac (135492703328042943661) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (135492703328042943661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135492703328042943661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082F04AtanMagnitude = N3.frac (135492703328042943661) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (135492703328042943661 : Int) * 3765237321875000000 = (135492703328042943661 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082F04AtanArgument = q11EdgeS002G029082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082F04AtanMagnitude = q11EdgeS002G029082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G029082F04AtanMagnitude = N3.frac (135492703328042943661) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (135492703328042943661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131727466006167943660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (135492703328042943661 : Int) = (3765237321875000000 : Int) * 1 * (135492703328042943661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082F04AtanMagnitude) = N3.frac (3765237321875000000) (135492703328042943661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082F04AtanReduced = N3.frac (3765237321875000000) (135492703328042943661) := rfl
  have hInt14 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 135492703328042943661 = (3765237321875000000 : Int) * 135492703328042943661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082F04AtanMagnitude) = q11EdgeS002G029082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082F04AtanIndex_exact : atIdx q11EdgeS002G029082F04AtanReduced = q11EdgeS002G029082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G029082F04AtanReduced = N3.frac (3765237321875000000) (135492703328042943661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (135492703328042943661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135492703328042943660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 135492703328042943661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105370804753042943660 rfl
  have hBridge13 : q11EdgeS002G029082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082F04AtanIndex]
theorem q11EdgeS002G029082F04AtanRatio_exact : (q11EdgeS002G029082F04AtanReduced - (q11EdgeS002G029082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082F04AtanReduced * ((q11EdgeS002G029082F04AtanIndex : Rat) / 4)) = q11EdgeS002G029082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G029082F04AtanReduced = N3.frac (3765237321875000000) (135492703328042943661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 135492703328042943661) * (135492703328042943661 : Int) = (3765237321875000000 : Int) * 135492703328042943661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082F04AtanReduced - ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (135492703328042943661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 135492703328042943661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082F04AtanReduced * ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082F04AtanReduced * ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (135492703328042943661 : Int) = (3765237321875000000 : Int) * 135492703328042943661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F04AtanReduced - ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F04AtanReduced * ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (135492703328042943661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082F04AtanRatio = N3.frac (3765237321875000000) (135492703328042943661) := rfl
  have hInt35 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (135492703328042943661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 135492703328042943661 = (3765237321875000000 : Int) * 135492703328042943661 := rfl
  have hBridge38 : ((q11EdgeS002G029082F04AtanReduced - ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F04AtanReduced * ((q11EdgeS002G029082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082F04AtanDown_exact : rdn q11EdgeS002G029082F04AtanRatio = q11EdgeS002G029082F04AtanDown := by
  have hBridge1 : q11EdgeS002G029082F04AtanRatio = N3.frac (3765237321875000000) (135492703328042943661) := rfl
  have hInt2 : 0 < (135492703328042943661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30554576852 : Int) * 135492703328042943661 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15803813553669264828 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((30554576852 : Int)+1) * 135492703328042943661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119688889774373678832 rfl
  have hBridge5 : (rdn q11EdgeS002G029082F04AtanRatio) = N3.frac (30554576852) 1099511627776 := root129_rdn_cert (30554576852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30554576852 : Int) * 274877906944 = (7638644213 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082F04AtanRatio) = q11EdgeS002G029082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082F04AtanUp_exact : rup q11EdgeS002G029082F04AtanRatio = q11EdgeS002G029082F04AtanUp := by
  have hBridge1 : q11EdgeS002G029082F04AtanRatio = N3.frac (3765237321875000000) (135492703328042943661) := rfl
  have hInt2 : 0 < (135492703328042943661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30554576853 : Int)-1) * 135492703328042943661 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15803813553669264827 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (30554576853 : Int) * 135492703328042943661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119688889774373678833 rfl
  have hBridge5 : (rup q11EdgeS002G029082F04AtanRatio) = N3.frac (30554576853) 1099511627776 := root129_rup_cert (30554576853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F04AtanUp = N3.frac (30554576853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30554576853 : Int) * 1099511627776 = (30554576853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082F04AtanRatio) = q11EdgeS002G029082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082F04AtanH0 : Rat := ((8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G029082F04AtanH1 : Rat := ((37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G029082F04AtanH2 : Rat := ((298767096563713367851985186696757659099356350406962892473744153841146253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G029082F04AtanH3 : Rat := ((564850829581674535365612717129295663621752888079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G029082F04AtanH4 : Rat := ((830611361016342372106175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G029082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F04AtanP1 : Rat := ((58348885412798389369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G029082F04AtanP2 : Rat := ((3404592428915876669356517395640532218161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G029082F04AtanP3 : Rat := ((198654173512093433568831969421743454299713342235813731130409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G029082F04AtanP4 : Rat := ((11591249607031308731784947588767659890328685561923263752492944343692250898221921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G029082F04AtanP5 : Rat := ((676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G029082F04AtanP6 : Rat := ((39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G029082F04AtanH6_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 6 0 = q11EdgeS002G029082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082F04AtanH5_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 5 1 = q11EdgeS002G029082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-58348885412798389369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH6)) = q11EdgeS002G029082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F04AtanDown ^ 2) 5 0 q11EdgeS002G029082F04AtanH6 q11EdgeS002G029082F04AtanH5 q11EdgeS002G029082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c11d1be526fda88e : q11EdgeS002G029082F04AtanH4 = N3.frac (830611361016342372106175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanH4_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 4 2 = q11EdgeS002G029082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH4 = N3.frac (830611361016342372106175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c11d1be526fda88e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-58348885412798389369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-58348885412798389369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH5) = N3.frac (-58348885412798389369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-58348885412798389369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830611361016342372106175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH5)) = N3.frac (830611361016342372106175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830611361016342372106175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830611361016342372106175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH5)) = q11EdgeS002G029082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F04AtanDown ^ 2) 4 1 q11EdgeS002G029082F04AtanH5 q11EdgeS002G029082F04AtanH4 q11EdgeS002G029082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60f3e29e546206b4 : q11EdgeS002G029082F04AtanH3 = N3.frac (564850829581674535365612717129295663621752888079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanH3_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 3 3 = q11EdgeS002G029082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH3 = N3.frac (564850829581674535365612717129295663621752888079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60f3e29e546206b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F04AtanH4 = N3.frac (830611361016342372106175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c11d1be526fda88e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-58348885412798389369 : Int) * (830611361016342372106175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-48465247126511076209789538957772912259253575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH4) = N3.frac (-48465247126511076209789538957772912259253575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-48465247126511076209789538957772912259253575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564850829581674535365612717129295663621752888079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH4)) = N3.frac (564850829581674535365612717129295663621752888079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564850829581674535365612717129295663621752888079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564850829581674535365612717129295663621752888079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH4)) = q11EdgeS002G029082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F04AtanDown ^ 2) 3 2 q11EdgeS002G029082F04AtanH4 q11EdgeS002G029082F04AtanH3 q11EdgeS002G029082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ae28ad3fec5a1a8 : q11EdgeS002G029082F04AtanH2 = N3.frac (298767096563713367851985186696757659099356350406962892473744153841146253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanH2_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 2 4 = q11EdgeS002G029082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH2 = N3.frac (298767096563713367851985186696757659099356350406962892473744153841146253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5ae28ad3fec5a1a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F04AtanH3 = N3.frac (564850829581674535365612717129295663621752888079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60f3e29e546206b4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58348885412798389369 : Int) * (564850829581674535365612717129295663621752888079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-32958416330585238256535317623201161986461390033395039346535320432151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH3) = N3.frac (-32958416330585238256535317623201161986461390033395039346535320432151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-32958416330585238256535317623201161986461390033395039346535320432151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298767096563713367851985186696757659099356350406962892473744153841146253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH3)) = N3.frac (298767096563713367851985186696757659099356350406962892473744153841146253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298767096563713367851985186696757659099356350406962892473744153841146253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298767096563713367851985186696757659099356350406962892473744153841146253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH3)) = q11EdgeS002G029082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F04AtanDown ^ 2) 2 3 q11EdgeS002G029082F04AtanH3 q11EdgeS002G029082F04AtanH2 q11EdgeS002G029082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_554607341e372791 : q11EdgeS002G029082F04AtanH1 = N3.frac (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanH1_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 1 5 = q11EdgeS002G029082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH1 = N3.frac (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_554607341e372791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F04AtanH2 = N3.frac (298767096563713367851985186696757659099356350406962892473744153841146253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5ae28ad3fec5a1a8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58348885412798389369 : Int) * (298767096563713367851985186696757659099356350406962892473744153841146253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-17432727082510582731711553419346750781325874354644649604794132848010469811082832919169384357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH2) = N3.frac (-17432727082510582731711553419346750781325874354644649604794132848010469811082832919169384357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-17432727082510582731711553419346750781325874354644649604794132848010469811082832919169384357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH2)) = N3.frac (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH2)) = q11EdgeS002G029082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F04AtanDown ^ 2) 1 4 q11EdgeS002G029082F04AtanH2 q11EdgeS002G029082F04AtanH1 q11EdgeS002G029082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0010917010f03725 : q11EdgeS002G029082F04AtanH0 = N3.frac (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanH0_exact : hsum (-q11EdgeS002G029082F04AtanDown ^ 2) 0 6 = q11EdgeS002G029082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge8 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (-58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F04AtanH0 = N3.frac (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0010917010f03725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F04AtanH1 = N3.frac (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_554607341e372791
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58348885412798389369 : Int) * (37626992115578792291509164768385961665449810040591857262151081371220955949815379497350014124123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2195493051380175401967142082665780063523904344578198010988991488867326262687513954626520028288419286942375649648387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH1) = N3.frac (-2195493051380175401967142082665780063523904344578198010988991488867326262687513954626520028288419286942375649648387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2195493051380175401967142082665780063523904344578198010988991488867326262687513954626520028288419286942375649648387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH1)) = N3.frac (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F04AtanDown ^ 2)) * q11EdgeS002G029082F04AtanH1)) = q11EdgeS002G029082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F04AtanDown ^ 2) 0 5 q11EdgeS002G029082F04AtanH1 q11EdgeS002G029082F04AtanH0 q11EdgeS002G029082F04AtanH1_exact hBridge33
theorem q11EdgeS002G029082F04AtanP0_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e141e15faaae21be : q11EdgeS002G029082F04AtanP1 = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanP1_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP1 = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e141e15faaae21be
  have hBridge2 : q11EdgeS002G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge10 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (58348885412798389369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04AtanP0 * (q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58348885412798389369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (58348885412798389369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F04AtanP0 * (q11EdgeS002G029082F04AtanDown ^ 2)) = q11EdgeS002G029082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04AtanDown ^ 2) 0 q11EdgeS002G029082F04AtanP0 q11EdgeS002G029082F04AtanP1 q11EdgeS002G029082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_836822aa7487beda : q11EdgeS002G029082F04AtanP2 = N3.frac (3404592428915876669356517395640532218161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanP2_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP2 = N3.frac (3404592428915876669356517395640532218161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_836822aa7487beda
  have hBridge2 : q11EdgeS002G029082F04AtanP1 = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e141e15faaae21be
  have hBridge3 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge10 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58348885412798389369 : Int) * (58348885412798389369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (3404592428915876669356517395640532218161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04AtanP1 * (q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (3404592428915876669356517395640532218161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3404592428915876669356517395640532218161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (3404592428915876669356517395640532218161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F04AtanP1 * (q11EdgeS002G029082F04AtanDown ^ 2)) = q11EdgeS002G029082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04AtanDown ^ 2) 1 q11EdgeS002G029082F04AtanP1 q11EdgeS002G029082F04AtanP2 q11EdgeS002G029082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a42bc0fe74ffea04 : q11EdgeS002G029082F04AtanP3 = N3.frac (198654173512093433568831969421743454299713342235813731130409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanP3_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP3 = N3.frac (198654173512093433568831969421743454299713342235813731130409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a42bc0fe74ffea04
  have hBridge2 : q11EdgeS002G029082F04AtanP2 = N3.frac (3404592428915876669356517395640532218161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_836822aa7487beda
  have hBridge3 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge10 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3404592428915876669356517395640532218161 : Int) * (58348885412798389369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (198654173512093433568831969421743454299713342235813731130409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04AtanP2 * (q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (198654173512093433568831969421743454299713342235813731130409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198654173512093433568831969421743454299713342235813731130409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (198654173512093433568831969421743454299713342235813731130409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F04AtanP2 * (q11EdgeS002G029082F04AtanDown ^ 2)) = q11EdgeS002G029082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04AtanDown ^ 2) 2 q11EdgeS002G029082F04AtanP2 q11EdgeS002G029082F04AtanP3 q11EdgeS002G029082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_378398be25298935 : q11EdgeS002G029082F04AtanP4 = N3.frac (11591249607031308731784947588767659890328685561923263752492944343692250898221921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanP4_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP4 = N3.frac (11591249607031308731784947588767659890328685561923263752492944343692250898221921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_378398be25298935
  have hBridge2 : q11EdgeS002G029082F04AtanP3 = N3.frac (198654173512093433568831969421743454299713342235813731130409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a42bc0fe74ffea04
  have hBridge3 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge10 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198654173512093433568831969421743454299713342235813731130409 : Int) * (58348885412798389369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (11591249607031308731784947588767659890328685561923263752492944343692250898221921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04AtanP3 * (q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (11591249607031308731784947588767659890328685561923263752492944343692250898221921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11591249607031308731784947588767659890328685561923263752492944343692250898221921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (11591249607031308731784947588767659890328685561923263752492944343692250898221921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F04AtanP3 * (q11EdgeS002G029082F04AtanDown ^ 2)) = q11EdgeS002G029082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04AtanDown ^ 2) 3 q11EdgeS002G029082F04AtanP3 q11EdgeS002G029082F04AtanP4 q11EdgeS002G029082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7141b5d2c8c6d3ce : q11EdgeS002G029082F04AtanP5 = N3.frac (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanP5_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP5 = N3.frac (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7141b5d2c8c6d3ce
  have hBridge2 : q11EdgeS002G029082F04AtanP4 = N3.frac (11591249607031308731784947588767659890328685561923263752492944343692250898221921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_378398be25298935
  have hBridge3 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge10 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11591249607031308731784947588767659890328685561923263752492944343692250898221921 : Int) * (58348885412798389369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04AtanP4 * (q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F04AtanP4 * (q11EdgeS002G029082F04AtanDown ^ 2)) = q11EdgeS002G029082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04AtanDown ^ 2) 4 q11EdgeS002G029082F04AtanP4 q11EdgeS002G029082F04AtanP5 q11EdgeS002G029082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5072ee634f401dc1 : q11EdgeS002G029082F04AtanP6 = N3.frac (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanP6_exact : (q11EdgeS002G029082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G029082F04AtanP6 = N3.frac (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5072ee634f401dc1
  have hBridge2 : q11EdgeS002G029082F04AtanP5 = N3.frac (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7141b5d2c8c6d3ce
  have hBridge3 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7638644213 : Int) * (7638644213 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (58348885412798389369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F04AtanDown ^ 2) = (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanDown) := pow_two q11EdgeS002G029082F04AtanDown
  have hBridge10 : (q11EdgeS002G029082F04AtanDown ^ 2) = N3.frac (58348885412798389369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (676336495111814193146994173625043859781271244336685475499647263822366106664217518300337534729157849 : Int) * (58348885412798389369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F04AtanP5 * (q11EdgeS002G029082F04AtanDown ^ 2)) = N3.frac (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F04AtanP5 * (q11EdgeS002G029082F04AtanDown ^ 2)) = q11EdgeS002G029082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F04AtanDown ^ 2) 5 q11EdgeS002G029082F04AtanP5 q11EdgeS002G029082F04AtanP6 q11EdgeS002G029082F04AtanP5_exact hBridge19
def q11EdgeS002G029082F04AtanSeries : QI := ⟨((64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Rat) / (45045 * 2 ^ 494)), ((64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G029082F04AtanShifted : QI := ⟨((64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Rat) / (45045 * 2 ^ 494)), ((64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G029082F04AtanPositive : QI := ⟨((67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G029082F04AtanValue : QI := ⟨((1696562110849 : Rat) / 1099511627776), ((1696562110851 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2cf0752030717d54 : q11EdgeS002G029082F04AtanSeries.lo = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e8a4c710e3f9eb0 : q11EdgeS002G029082F04AtanSeries.hi = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanSeries_exact : atser q11EdgeS002G029082F04AtanRatio = q11EdgeS002G029082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082F04AtanRatio q11EdgeS002G029082F04AtanDown q11EdgeS002G029082F04AtanUp q11EdgeS002G029082F04AtanH0 q11EdgeS002G029082F04AtanP6 q11EdgeS002G029082F04AtanSeries
    q11EdgeS002G029082F04AtanDown_exact q11EdgeS002G029082F04AtanUp_exact q11EdgeS002G029082F04AtanH0_exact q11EdgeS002G029082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04AtanDown = N3.frac (7638644213) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G029082F04AtanUp = N3.frac (30554576853) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082F04AtanH0 = N3.frac (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0010917010f03725
  have hBridge7 : q11EdgeS002G029082F04AtanP6 = N3.frac (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5072ee634f401dc1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7638644213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7638644213 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7638644213 : Int) * (8530801473855299229007212479604685584599057131415595096016563298868096794877177159079775515795226124175242998501171453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (65163757310516652255039305342593712068482109682144115978138100595046977032512397351980507649068294126457639328369740993179251489 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanH0) = N3.frac (65163757310516652255039305342593712068482109682144115978138100595046977032512397351980507649068294126457639328369740993179251489) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7638644213 : Int) * (39463480653772924350933191627191189630378766429300008384597462783526201419148712939936039134148754223400826708964507281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) = N3.frac (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) / (13 : Rat)) = N3.frac (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((65163757310516652255039305342593712068482109682144115978138100595046977032512397351980507649068294126457639328369740993179251489 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanH0) - ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) / (13 : Rat))) = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((65163757310516652255039305342593712068482109682144115978138100595046977032512397351980507649068294126457639328369740993179251489 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (301447488120780005209342605372664034114678373183251182687856887425865290204252703485040641922206912129740034119847568764407014853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (64007245831575416108670375969891578677219578300895942533316077972713936698880848976782344732399049051095995416492702880377509333754944318386294394681197 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanH0) + ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) / (13 : Rat))) = N3.frac (64007245831575416108670375969891578677219578300895942533316077972713936698880848976782344732399049051095995416492702880377509333754944318386294394681197) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30554576853 : Int) * 274877906944 - (7638644213 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G029082F04AtanUp - q11EdgeS002G029082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((64007245831575416108670375969891578677219578300895942533316077972713936698880848976782344732399049051095995416492702880377509333754944318386294394681197 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanH0) + ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F04AtanUp - q11EdgeS002G029082F04AtanDown)) = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082F04AtanSeries.lo = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cf0752030717d54
  have hBridge52 : q11EdgeS002G029082F04AtanSeries.hi = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e8a4c710e3f9eb0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanH0) - ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) / (13 : Rat))) = q11EdgeS002G029082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanH0) + ((q11EdgeS002G029082F04AtanDown * q11EdgeS002G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F04AtanUp - q11EdgeS002G029082F04AtanDown)) = q11EdgeS002G029082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04cd1a9f1b202d67 : q11EdgeS002G029082F04AtanShifted.lo = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_827485e1d4a21839 : q11EdgeS002G029082F04AtanShifted.hi = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanShifted_exact : atanS q11EdgeS002G029082F04AtanReduced = q11EdgeS002G029082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082F04AtanReduced q11EdgeS002G029082F04AtanRatio q11EdgeS002G029082F04AtanIndex q11EdgeS002G029082F04AtanSeries q11EdgeS002G029082F04AtanShifted
    q11EdgeS002G029082F04AtanIndex_exact q11EdgeS002G029082F04AtanRatio_exact q11EdgeS002G029082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04AtanSeries.lo = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cf0752030717d54
  have hBridge5 : q11EdgeS002G029082F04AtanSeries.hi = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e8a4c710e3f9eb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082F04AtanSeries.lo) = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082F04AtanSeries.hi) = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082F04AtanShifted.lo = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04cd1a9f1b202d67
  have hBridge17 : q11EdgeS002G029082F04AtanShifted.hi = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_827485e1d4a21839
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082F04AtanSeries.lo) = q11EdgeS002G029082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082F04AtanSeries.hi) = q11EdgeS002G029082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_81e28bb39268f199 : q11EdgeS002G029082F04AtanPositive.lo = N3.frac (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7f29414725c77db : q11EdgeS002G029082F04AtanPositive.hi = N3.frac (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F04AtanPositive_exact : atanP q11EdgeS002G029082F04AtanMagnitude = q11EdgeS002G029082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082F04AtanMagnitude q11EdgeS002G029082F04AtanReduced q11EdgeS002G029082F04AtanShifted q11EdgeS002G029082F04AtanPositive
    q11EdgeS002G029082F04AtanReduced_exact q11EdgeS002G029082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04AtanMagnitude = N3.frac (135492703328042943661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (135492703328042943661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131727466006167943660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082F04AtanShifted.lo = N3.frac (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04cd1a9f1b202d67
  have hBridge24 : q11EdgeS002G029082F04AtanShifted.hi = N3.frac (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_827485e1d4a21839
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (64007245833670804930167695162518413296503748812893368139214333462338239164294730367698697337597658707377690124376513938665781972795972550729395014170477 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F04AtanShifted.hi) = N3.frac (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (64007245831575416106581344877214573241118834045663380776901356846554006002854000746921098271283577815944663767971808979318410897304400666848953781749907 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F04AtanShifted.lo) = N3.frac (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082F04AtanPositive.lo = N3.frac (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81e28bb39268f199
  have hBridge46 : q11EdgeS002G029082F04AtanPositive.hi = N3.frac (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7f29414725c77db
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F04AtanShifted.hi) = q11EdgeS002G029082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F04AtanShifted.lo) = q11EdgeS002G029082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082F04AtanValue_exact : atanI q11EdgeS002G029082F04AtanArgument = q11EdgeS002G029082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082F04AtanArgument q11EdgeS002G029082F04AtanMagnitude q11EdgeS002G029082F04AtanPositive q11EdgeS002G029082F04AtanValue
    q11EdgeS002G029082F04AtanMagnitude_exact q11EdgeS002G029082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04AtanArgument = N3.frac (135492703328042943661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (135492703328042943661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135492703328042943661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F04AtanPositive.lo = N3.frac (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81e28bb39268f199
  have hBridge10 : q11EdgeS002G029082F04AtanPositive.hi = N3.frac (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7f29414725c77db
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696562110849 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39668094397960402238827195632486463148036735936349788196280984989022920841100318982661237292445373375135127006846972610439642439706617688398506699931384978296052645888 rfl
  have hInt13 : (67805429116263996894418881472424508964514162604598429804434807874303020309010789925620956077394671248672782210117111817606592806678527209408389460706483993957891821063 : Int) * 1099511627776 < ((1696562110849 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4275394179847057155730319122523904427727515106257594769484866650453601026129788004313509086459312825144374278266702804662061955441363815233318605668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G029082F04AtanPositive.lo) = N3.frac (1696562110849) 1099511627776 := root129_rdn_cert (1696562110849 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696562110851 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39668094683352442861230583215906725729204444987159453943400238659187019123578790660738734037862399173095289830904870673235053303077924559804966858026226466087675887615 rfl
  have hInt17 : (67805429116303963264717379095010656247894896092970611223046222219874490626119296186167764938453426170727579082659613172179526779235145160074757228600890168871070478841 : Int) * 1099511627776 ≤ (1696562110851 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4275393894455016533326931539103641846559806055447929022365612980289502743651316326236012341042287027184211454208804741866651092070056943826858447573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G029082F04AtanPositive.hi) = N3.frac (1696562110851) 1099511627776 := root129_rup_cert (1696562110851 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082F04AtanValue.lo = N3.frac (1696562110849) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082F04AtanValue.hi = N3.frac (1696562110851) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696562110849 : Int) * 1099511627776 = (1696562110849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082F04AtanPositive.lo) = q11EdgeS002G029082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696562110851 : Int) * 1099511627776 = (1696562110851 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082F04AtanPositive.hi) = q11EdgeS002G029082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082F04 : EV := ⟨⟨((7370188826209 : Rat) / 1099511627776), ((1842547206619 : Rat) / 274877906944)⟩, ⟨((4244612192893 : Rat) / 2199023255552), ((2122306096485 : Rat) / 1099511627776)⟩, ⟨((1696562110849 : Rat) / 1099511627776), ((1696562110851 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082F04AtU_exact : edge q11EdgeS002G029082F04U q11EdgeS002G029082Y = q11EdgeS002G029082F04 := by
  refine q11Edge082_exact q11EdgeS002G029082F04U q11EdgeS002G029082Y q11EdgeS002G029082F04LogArgument q11EdgeS002G029082F04AtanArgument q11EdgeS002G029082F04LogValue q11EdgeS002G029082F04AtanValue q11EdgeS002G029082F04
    q11EdgeS002G029082F04LogArgument_exact q11EdgeS002G029082F04AtanArgument_exact q11EdgeS002G029082F04LogValue_exact q11EdgeS002G029082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F04U = N3.frac (135492703328042943661) (19669665174960445000) := rfl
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
  have hInt17 : 0 < (19669665174960445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19669665174960444999 rfl
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (135492703328042943661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135492703328042943661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082F04LogValue.lo = N3.frac (4244612192893) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082F04LogValue.hi = N3.frac (2122306096485) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244612192893 : Int) * (2199023255552 : Int) = (4244612192893 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) = N3.frac (4244612192893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2122306096485 : Int) * (1099511627776 : Int) = (2122306096485 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) = N3.frac (2122306096485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082F04AtanValue.lo = N3.frac (1696562110849) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082F04AtanValue.hi = N3.frac (1696562110851) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244612192893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045588937341 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045588937341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (135492703328042943661 : Int) * (2045588937341 : Int) * (43254051148659317436726640640000 : Int) = (277162375018270739248718522145401 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) - (1 : Rat))) = N3.frac (277162375018270739248718522145401) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1696562110849 : Int) * (540675639358241467959083008 : Int) = (159698974466192141063046875 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.lo) = N3.frac (159698974466192141063046875) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((277162375018270739248718522145401 : Int) * 540675639358241467959083008 + (159698974466192141063046875 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (289938292975566110533762272145401 : Int) * 43254051148659317436726640640000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.lo)) = N3.frac (289938292975566110533762272145401) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2122306096485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022794468709 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022794468709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (135492703328042943661 : Int) * (1022794468709 : Int) * (21627025574329658718363320320000 : Int) = (138581187514351838702488914403649 : Int) * 19669665174960445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) - (1 : Rat))) = N3.frac (138581187514351838702488914403649) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1696562110851 : Int) * (540675639358241467959083008 : Int) = (159698974466380402929140625 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.hi) = N3.frac (159698974466380402929140625) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((138581187514351838702488914403649 : Int) * 540675639358241467959083008 + (159698974466380402929140625 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (144969146493007054819654539403649 : Int) * 21627025574329658718363320320000 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.hi)) = N3.frac (144969146493007054819654539403649) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7370188826209 : Int) * 43254051148659317436726640640000 ≤ (289938292975566110533762272145401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38017845058649846284800728498176 rfl
  have hInt80 : (289938292975566110533762272145401 : Int) * 1099511627776 < ((7370188826209 : Int)+1) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5236206090009471151925912141823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.lo))) = N3.frac (7370188826209) 1099511627776 := root129_rdn_cert (7370188826209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7370188826476 : Int)-1) * 21627025574329658718363320320000 < (144969146493007054819654539403649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10068371528616415748322832154623 rfl
  have hInt84 : (144969146493007054819654539403649 : Int) * 1099511627776 ≤ (7370188826476 : Int) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11558654045713242970040488165376 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.hi))) = N3.frac (7370188826476) 1099511627776 := root129_rup_cert (7370188826476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082F04.g.lo = N3.frac (7370188826209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7370188826209 : Int) * 1099511627776 = (7370188826209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.lo))) = q11EdgeS002G029082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082F04.g.hi = N3.frac (1842547206619) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7370188826476 : Int) * 274877906944 = (1842547206619 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F04AtanValue.hi))) = q11EdgeS002G029082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082F04.l.lo = N3.frac (4244612192893) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244612192893 : Int) * 2199023255552 = (4244612192893 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.lo) = q11EdgeS002G029082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082F04.l.hi = N3.frac (2122306096485) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2122306096485 : Int) * 1099511627776 = (2122306096485 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F04LogValue.hi) = q11EdgeS002G029082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082F04.a.lo = N3.frac (1696562110849) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696562110849 : Int) * 1099511627776 = (1696562110849 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082F04AtanValue.lo = q11EdgeS002G029082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082F04.a.hi = N3.frac (1696562110851) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696562110851 : Int) * 1099511627776 = (1696562110851 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082F04AtanValue.hi = q11EdgeS002G029082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082F04_exact : edge (q11EdgeS002G029082X + frequencyEdge 4) q11EdgeS002G029082Y = q11EdgeS002G029082F04 := by
  rw [q11EdgeS002G029082F04U_exact]
  exact q11EdgeS002G029082F04AtU_exact

end Li2Lean.P0.Q11Data
end
