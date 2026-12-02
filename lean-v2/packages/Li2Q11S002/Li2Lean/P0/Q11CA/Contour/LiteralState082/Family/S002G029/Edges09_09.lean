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
def q11EdgeS002G029082F00U : Rat := ((56814042628201163661 : Rat) / 19669665174960445000)
def q11EdgeS002G029082F00LogArgument : Rat := ((3242012451849099410360073174034506922921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082F00AtanArgument : Rat := ((56814042628201163661 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082F00U_exact : q11EdgeS002G029082X + frequencyEdge 0 = q11EdgeS002G029082F00U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 2 + (1 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (56814042628201163661 : Int) * 19669665174960445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G029082X + frequencyEdge 0) = N3.frac (56814042628201163661) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082F00U = N3.frac (56814042628201163661) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56814042628201163661 : Int) * 19669665174960445000 = (56814042628201163661 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X + frequencyEdge 0) = q11EdgeS002G029082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082F00LogArgument_exact : q11EdgeS002G029082F00U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082F00LogArgument := by
  have hBridge1 : q11EdgeS002G029082F00U = N3.frac (56814042628201163661) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56814042628201163661 : Int) * (56814042628201163661 : Int) * (386895728095051713413007314598025000000 : Int) = (3227835439759058988006557549034506922921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082F00U * q11EdgeS002G029082F00U) = N3.frac (3227835439759058988006557549034506922921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00U ^ 2) = (q11EdgeS002G029082F00U * q11EdgeS002G029082F00U) := pow_two q11EdgeS002G029082F00U
  have hBridge8 : (q11EdgeS002G029082F00U ^ 2) = N3.frac (3227835439759058988006557549034506922921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3227835439759058988006557549034506922921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (3242012451849099410360073174034506922921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082F00U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (3242012451849099410360073174034506922921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082F00LogArgument = N3.frac (3242012451849099410360073174034506922921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3242012451849099410360073174034506922921 : Int) * 386895728095051713413007314598025000000 = (3242012451849099410360073174034506922921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082F00U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082F00AtanArgument_exact : q11EdgeS002G029082F00U / q11EdgeS002G029082Y = q11EdgeS002G029082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G029082F00U = N3.frac (56814042628201163661) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56814042628201163661 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (56814042628201163661 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082F00U / q11EdgeS002G029082Y) = N3.frac (56814042628201163661) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082F00AtanArgument = N3.frac (56814042628201163661) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56814042628201163661 : Int) * 3765237321875000000 = (56814042628201163661 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082F00U / q11EdgeS002G029082Y) = q11EdgeS002G029082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082F00LogK : Int := 3
def q11EdgeS002G029082F00LogDown : Rat := ((575838354069 : Rat) / 549755813888)
def q11EdgeS002G029082F00LogUp : Rat := ((1151676708139 : Rat) / 1099511627776)
def q11EdgeS002G029082F00LogY : Rat := ((26082540181 : Rat) / 1125594167957)
theorem q11EdgeS002G029082F00LogK_exact : logRed q11EdgeS002G029082F00LogArgument = q11EdgeS002G029082F00LogK := by
  have hBridge1 : q11EdgeS002G029082F00LogArgument = N3.frac (3242012451849099410360073174034506922921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (52020390666296328390203552440606075481 : Int) * 3242012451849099410360073174034506922921 + (-435907512136586863062736396075806569647 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082F00LogArgument.num = (3242012451849099410360073174034506922921 : Int) ∧ q11EdgeS002G029082F00LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (52020390666296328390203552440606075481) (-435907512136586863062736396075806569647) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3242012451849099410360073174034506922921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3242012451849099410360073174034506922921 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3242012451849099410360073174034506922921 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3095165824760413707304058516784200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3242012451849099410360073174034506922921 : Int) * 1 * (3095165824760413707304058516784200000000 : Int) = (3242012451849099410360073174034506922921 : Int) * 386895728095051713413007314598025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082F00LogArgument / pow2z (3 : Int)) = N3.frac (3242012451849099410360073174034506922921) (3095165824760413707304058516784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3095165824760413707304058516784200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3095165824760413707304058516784199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3242012451849099410360073174034506922921 : Int) * 3 ≤ (4 : Int) * 3095165824760413707304058516784200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2654625943494356598136014545033279231237 rfl
  have hBridge42 : (q11EdgeS002G029082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3095165824760413707304058516784200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3095165824760413707304058516784199999999 rfl
  have hInt45 : (2 : Int) * 3095165824760413707304058516784200000000 ≤ (3242012451849099410360073174034506922921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3535705706026470816472102488535120768763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G029082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 128 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G029082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3242012451849099410360073174034506922921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G029082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G029082F00LogDown_exact : rdn (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK) = q11EdgeS002G029082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogArgument = N3.frac (3242012451849099410360073174034506922921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3095165824760413707304058516784200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3242012451849099410360073174034506922921 : Int) * 1 * (3095165824760413707304058516784200000000 : Int) = (3242012451849099410360073174034506922921 : Int) * 386895728095051713413007314598025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK) = N3.frac (3242012451849099410360073174034506922921) (3095165824760413707304058516784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3095165824760413707304058516784200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1151676708138 : Int) * 3095165824760413707304058516784200000000 ≤ (3242012451849099410360073174034506922921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1353082841695094603801366284590074653696 rfl
  have hInt18 : (3242012451849099410360073174034506922921 : Int) * 1099511627776 < ((1151676708138 : Int)+1) * 3095165824760413707304058516784200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1742082983065319103502692232194125346303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK)) = N3.frac (1151676708138) 1099511627776 := root129_rdn_cert (1151676708138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F00LogDown = N3.frac (575838354069) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151676708138 : Int) * 549755813888 = (575838354069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK)) = q11EdgeS002G029082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F00LogUp_exact : rup (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK) = q11EdgeS002G029082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogArgument = N3.frac (3242012451849099410360073174034506922921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3095165824760413707304058516784200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3242012451849099410360073174034506922921 : Int) * 1 * (3095165824760413707304058516784200000000 : Int) = (3242012451849099410360073174034506922921 : Int) * 386895728095051713413007314598025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK) = N3.frac (3242012451849099410360073174034506922921) (3095165824760413707304058516784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3095165824760413707304058516784200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1151676708139 : Int)-1) * 3095165824760413707304058516784200000000 < (3242012451849099410360073174034506922921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1353082841695094603801366284590074653695 rfl
  have hInt18 : (3242012451849099410360073174034506922921 : Int) * 1099511627776 ≤ (1151676708139 : Int) * 3095165824760413707304058516784200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1742082983065319103502692232194125346304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK)) = N3.frac (1151676708139) 1099511627776 := root129_rup_cert (1151676708139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F00LogUp = N3.frac (1151676708139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151676708139 : Int) * 1099511627776 = (1151676708139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082F00LogArgument / pow2z q11EdgeS002G029082F00LogK)) = q11EdgeS002G029082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F00LogY_exact : logCoordinate q11EdgeS002G029082F00LogDown = q11EdgeS002G029082F00LogY := by
  have hBridge1 : q11EdgeS002G029082F00LogDown = N3.frac (575838354069) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((575838354069 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (26082540181 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082F00LogDown - (1 : Rat)) = N3.frac (26082540181) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((575838354069 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1125594167957 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082F00LogDown + (1 : Rat)) = N3.frac (1125594167957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26082540181 : Int) * 549755813888 * (1125594167957 : Int) = (26082540181 : Int) * 549755813888 * (1125594167957 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082F00LogDown - (1 : Rat)) / (q11EdgeS002G029082F00LogDown + (1 : Rat))) = N3.frac (26082540181) (1125594167957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082F00LogDown = ((q11EdgeS002G029082F00LogDown - (1 : Rat)) / (q11EdgeS002G029082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082F00LogDown = N3.frac (26082540181) (1125594167957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt23 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26082540181 : Int) * 1125594167957 = (26082540181 : Int) * 1125594167957 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082F00LogDown = q11EdgeS002G029082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082F00LogH0 : Rat := ((1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916 : Rat) / 1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255)
def q11EdgeS002G029082F00LogH1 : Rat := ((425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901 : Rat) / 1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495)
def q11EdgeS002G029082F00LogH2 : Rat := ((201415461545472790820476569383060372425547813501798497286978802650371554976 : Rat) / 1006691042435106441039670541313617170043379525694961098218401874397815429255)
def q11EdgeS002G029082F00LogH3 : Rat := ((22711504660983799715904168899937042178350451106825 : Rat) / 158914136167919488148997140413312258253852872765299)
def q11EdgeS002G029082F00LogH4 : Rat := ((13942707230447563696707188 : Rat) / 125429260862942301429831051)
def q11EdgeS002G029082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F00LogP1 : Rat := ((680298902293479512761 : Rat) / 1266962230938811125553849)
def q11EdgeS002G029082F00LogP2 : Rat := ((462806596461713184667736801254433961843121 : Rat) / 1605193294625449375242395357710224830846998714801)
def q11EdgeS002G029082F00LogP3 : Rat := ((314846819547084819000544912746000658982125085265712016599567081 : Rat) / 2033719277646679678868021295583064989986625304434264844885660352318819049)
def q11EdgeS002G029082F00LogP4 : Rat := ((214189945728475030861968384921009849183009665082379251373028001731028752975415020641 : Rat) / 2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601)
def q11EdgeS002G029082F00LogP5 : Rat := ((145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801 : Rat) / 3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249)
def q11EdgeS002G029082F00LogP6 : Rat := ((99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561 : Rat) / 4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401)
theorem q11EdgeS002G029082F00LogH6_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 6 0 = q11EdgeS002G029082F00LogH6 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082F00LogH5_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 5 1 = q11EdgeS002G029082F00LogH5 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (680298902293479512761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1266962230938811125553849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH6)) = q11EdgeS002G029082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 5 0 q11EdgeS002G029082F00LogH6 q11EdgeS002G029082F00LogH5 q11EdgeS002G029082F00LogH6_exact hBridge32
theorem q11EdgeS002G029082F00LogH4_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 4 2 = q11EdgeS002G029082F00LogH4 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH4 = N3.frac (13942707230447563696707188) (125429260862942301429831051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13936584540326922381092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (680298902293479512761 : Int) * (1 : Int) * (13936584540326922381092339 : Int) = (680298902293479512761 : Int) * 1266962230938811125553849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH5) = N3.frac (680298902293479512761) (13936584540326922381092339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13936584540326922381092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125429260862942301429831051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13936584540326922381092339 + (680298902293479512761 : Int) * 9) * (125429260862942301429831051 : Int) = (13942707230447563696707188 : Int) * 9 * 13936584540326922381092339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH5)) = N3.frac (13942707230447563696707188) (125429260862942301429831051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125429260862942301429831051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125429260862942301429831051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13942707230447563696707188 : Int) * 125429260862942301429831051 = (13942707230447563696707188 : Int) * 125429260862942301429831051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH5)) = q11EdgeS002G029082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 4 1 q11EdgeS002G029082F00LogH5 q11EdgeS002G029082F00LogH4 q11EdgeS002G029082F00LogH5_exact hBridge32
theorem q11EdgeS002G029082F00LogH3_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 3 3 = q11EdgeS002G029082F00LogH3 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH3 = N3.frac (22711504660983799715904168899937042178350451106825) (158914136167919488148997140413312258253852872765299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F00LogH4 = N3.frac (13942707230447563696707188) (125429260862942301429831051) := rfl
  have hInt19 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125429260862942301429831051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158914136167919488148997140413312258253852872765299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (680298902293479512761 : Int) * (13942707230447563696707188 : Int) * (158914136167919488148997140413312258253852872765299 : Int) = (9485208423872837476005983749576713514326426068 : Int) * 1266962230938811125553849 * 125429260862942301429831051 := rfl
  have hBridge23 : ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH4) = N3.frac (9485208423872837476005983749576713514326426068) (158914136167919488148997140413312258253852872765299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158914136167919488148997140413312258253852872765299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158914136167919488148997140413312258253852872765299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158914136167919488148997140413312258253852872765299 + (9485208423872837476005983749576713514326426068 : Int) * 7) * (158914136167919488148997140413312258253852872765299 : Int) = (22711504660983799715904168899937042178350451106825 : Int) * 7 * 158914136167919488148997140413312258253852872765299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH4)) = N3.frac (22711504660983799715904168899937042178350451106825) (158914136167919488148997140413312258253852872765299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158914136167919488148997140413312258253852872765299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158914136167919488148997140413312258253852872765299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22711504660983799715904168899937042178350451106825 : Int) * 158914136167919488148997140413312258253852872765299 = (22711504660983799715904168899937042178350451106825 : Int) * 158914136167919488148997140413312258253852872765299 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH4)) = q11EdgeS002G029082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 3 2 q11EdgeS002G029082F00LogH4 q11EdgeS002G029082F00LogH3 q11EdgeS002G029082F00LogH4_exact hBridge32
theorem q11EdgeS002G029082F00LogH2_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 2 4 = q11EdgeS002G029082F00LogH2 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH2 = N3.frac (201415461545472790820476569383060372425547813501798497286978802650371554976) (1006691042435106441039670541313617170043379525694961098218401874397815429255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F00LogH3 = N3.frac (22711504660983799715904168899937042178350451106825) (158914136167919488148997140413312258253852872765299) := rfl
  have hInt19 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158914136167919488148997140413312258253852872765299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201338208487021288207934108262723434008675905138992219643680374879563085851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (680298902293479512761 : Int) * (22711504660983799715904168899937042178350451106825 : Int) * (201338208487021288207934108262723434008675905138992219643680374879563085851 : Int) = (15450611690300522508492224067387683374381672561255528659685554161693825 : Int) * 1266962230938811125553849 * 158914136167919488148997140413312258253852872765299 := rfl
  have hBridge23 : ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH3) = N3.frac (15450611690300522508492224067387683374381672561255528659685554161693825) (201338208487021288207934108262723434008675905138992219643680374879563085851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201338208487021288207934108262723434008675905138992219643680374879563085851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1006691042435106441039670541313617170043379525694961098218401874397815429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201338208487021288207934108262723434008675905138992219643680374879563085851 + (15450611690300522508492224067387683374381672561255528659685554161693825 : Int) * 5) * (1006691042435106441039670541313617170043379525694961098218401874397815429255 : Int) = (201415461545472790820476569383060372425547813501798497286978802650371554976 : Int) * 5 * 201338208487021288207934108262723434008675905138992219643680374879563085851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH3)) = N3.frac (201415461545472790820476569383060372425547813501798497286978802650371554976) (1006691042435106441039670541313617170043379525694961098218401874397815429255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1006691042435106441039670541313617170043379525694961098218401874397815429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1006691042435106441039670541313617170043379525694961098218401874397815429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201415461545472790820476569383060372425547813501798497286978802650371554976 : Int) * 1006691042435106441039670541313617170043379525694961098218401874397815429255 = (201415461545472790820476569383060372425547813501798497286978802650371554976 : Int) * 1006691042435106441039670541313617170043379525694961098218401874397815429255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH3)) = q11EdgeS002G029082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 2 3 q11EdgeS002G029082F00LogH3 q11EdgeS002G029082F00LogH2 q11EdgeS002G029082F00LogH3_exact hBridge32
theorem q11EdgeS002G029082F00LogH1_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 1 5 = q11EdgeS002G029082F00LogH1 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH1 = N3.frac (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901) (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F00LogH2 = N3.frac (201415461545472790820476569383060372425547813501798497286978802650371554976) (1006691042435106441039670541313617170043379525694961098218401874397815429255) := rfl
  have hInt19 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1006691042435106441039670541313617170043379525694961098218401874397815429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (680298902293479512761 : Int) * (201415461545472790820476569383060372425547813501798497286978802650371554976 : Int) * (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) = (137022717394319674182943175963399125765168622740271264784598378521306978133771655741970405048736 : Int) * 1266962230938811125553849 * 1006691042435106441039670541313617170043379525694961098218401874397815429255 := rfl
  have hBridge23 : ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH2) = N3.frac (137022717394319674182943175963399125765168622740271264784598378521306978133771655741970405048736) (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 + (137022717394319674182943175963399125765168622740271264784598378521306978133771655741970405048736 : Int) * 3) * (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) = (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901 : Int) * 3 * 1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH2)) = N3.frac (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901) (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901 : Int) * 1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 = (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901 : Int) * 1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH2)) = q11EdgeS002G029082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 1 4 q11EdgeS002G029082F00LogH2 q11EdgeS002G029082F00LogH1 q11EdgeS002G029082F00LogH2_exact hBridge32
theorem q11EdgeS002G029082F00LogH0_exact : hsum (q11EdgeS002G029082F00LogY ^ 2) 0 6 = q11EdgeS002G029082F00LogH0 := by
  have hBridge1 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt2 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge6 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge8 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F00LogH0 = N3.frac (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916) (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F00LogH1 = N3.frac (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901) (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495) := rfl
  have hInt19 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (680298902293479512761 : Int) * (425283532380627598827671060528246091428373743114266004629132601111693977668136271343942016922532901 : Int) * (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) = (289319920242034405421704663793875633632724071276567008144906391535393398647966141287040466333035941384635274467471849661 : Int) * 1266962230938811125553849 * 1275439528989699837460464352056848076907825723474577200093044008199518012070007499064600139552452495 := rfl
  have hBridge23 : ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH1) = N3.frac (289319920242034405421704663793875633632724071276567008144906391535393398647966141287040466333035941384635274467471849661) (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 + (289319920242034405421704663793875633632724071276567008144906391535393398647966141287040466333035941384635274467471849661 : Int) * 1) * (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) = (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916 : Int) * 1 * 1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH1)) = N3.frac (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916) (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916 : Int) * 1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 = (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916 : Int) * 1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F00LogY ^ 2) * q11EdgeS002G029082F00LogH1)) = q11EdgeS002G029082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 0 5 q11EdgeS002G029082F00LogH1 q11EdgeS002G029082F00LogH0 q11EdgeS002G029082F00LogH1_exact hBridge32
theorem q11EdgeS002G029082F00LogP0_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F00LogP0 := by
  have hBridge1 : q11EdgeS002G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082F00LogP1_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F00LogP1 := by
  have hBridge1 : q11EdgeS002G029082F00LogP1 = N3.frac (680298902293479512761) (1266962230938811125553849) := rfl
  have hBridge2 : q11EdgeS002G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt4 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge8 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge10 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (680298902293479512761 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1 * 1266962230938811125553849 := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogP0 * (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680298902293479512761 : Int) * 1266962230938811125553849 = (680298902293479512761 : Int) * 1266962230938811125553849 := rfl
  have hBridge19 : (q11EdgeS002G029082F00LogP0 * (q11EdgeS002G029082F00LogY ^ 2)) = q11EdgeS002G029082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 0 q11EdgeS002G029082F00LogP0 q11EdgeS002G029082F00LogP1 q11EdgeS002G029082F00LogP0_exact hBridge19
theorem q11EdgeS002G029082F00LogP2_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F00LogP2 := by
  have hBridge1 : q11EdgeS002G029082F00LogP2 = N3.frac (462806596461713184667736801254433961843121) (1605193294625449375242395357710224830846998714801) := rfl
  have hBridge2 : q11EdgeS002G029082F00LogP1 = N3.frac (680298902293479512761) (1266962230938811125553849) := rfl
  have hBridge3 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt4 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge8 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge10 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge9.trans hBridge8
  have hInt11 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1605193294625449375242395357710224830846998714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (680298902293479512761 : Int) * (680298902293479512761 : Int) * (1605193294625449375242395357710224830846998714801 : Int) = (462806596461713184667736801254433961843121 : Int) * 1266962230938811125553849 * 1266962230938811125553849 := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogP1 * (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (462806596461713184667736801254433961843121) (1605193294625449375242395357710224830846998714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1605193294625449375242395357710224830846998714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1605193294625449375242395357710224830846998714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462806596461713184667736801254433961843121 : Int) * 1605193294625449375242395357710224830846998714801 = (462806596461713184667736801254433961843121 : Int) * 1605193294625449375242395357710224830846998714801 := rfl
  have hBridge19 : (q11EdgeS002G029082F00LogP1 * (q11EdgeS002G029082F00LogY ^ 2)) = q11EdgeS002G029082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 1 q11EdgeS002G029082F00LogP1 q11EdgeS002G029082F00LogP2 q11EdgeS002G029082F00LogP1_exact hBridge19
theorem q11EdgeS002G029082F00LogP3_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F00LogP3 := by
  have hBridge1 : q11EdgeS002G029082F00LogP3 = N3.frac (314846819547084819000544912746000658982125085265712016599567081) (2033719277646679678868021295583064989986625304434264844885660352318819049) := rfl
  have hBridge2 : q11EdgeS002G029082F00LogP2 = N3.frac (462806596461713184667736801254433961843121) (1605193294625449375242395357710224830846998714801) := rfl
  have hBridge3 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt4 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge8 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge10 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge9.trans hBridge8
  have hInt11 : (1605193294625449375242395357710224830846998714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2033719277646679678868021295583064989986625304434264844885660352318819049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462806596461713184667736801254433961843121 : Int) * (680298902293479512761 : Int) * (2033719277646679678868021295583064989986625304434264844885660352318819049 : Int) = (314846819547084819000544912746000658982125085265712016599567081 : Int) * 1605193294625449375242395357710224830846998714801 * 1266962230938811125553849 := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogP2 * (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (314846819547084819000544912746000658982125085265712016599567081) (2033719277646679678868021295583064989986625304434264844885660352318819049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2033719277646679678868021295583064989986625304434264844885660352318819049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2033719277646679678868021295583064989986625304434264844885660352318819049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314846819547084819000544912746000658982125085265712016599567081 : Int) * 2033719277646679678868021295583064989986625304434264844885660352318819049 = (314846819547084819000544912746000658982125085265712016599567081 : Int) * 2033719277646679678868021295583064989986625304434264844885660352318819049 := rfl
  have hBridge19 : (q11EdgeS002G029082F00LogP2 * (q11EdgeS002G029082F00LogY ^ 2)) = q11EdgeS002G029082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 2 q11EdgeS002G029082F00LogP2 q11EdgeS002G029082F00LogP3 q11EdgeS002G029082F00LogP2_exact hBridge19
theorem q11EdgeS002G029082F00LogP4_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F00LogP4 := by
  have hBridge1 : q11EdgeS002G029082F00LogP4 = N3.frac (214189945728475030861968384921009849183009665082379251373028001731028752975415020641) (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601) := rfl
  have hBridge2 : q11EdgeS002G029082F00LogP3 = N3.frac (314846819547084819000544912746000658982125085265712016599567081) (2033719277646679678868021295583064989986625304434264844885660352318819049) := rfl
  have hBridge3 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt4 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge8 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge10 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge9.trans hBridge8
  have hInt11 : (2033719277646679678868021295583064989986625304434264844885660352318819049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314846819547084819000544912746000658982125085265712016599567081 : Int) * (680298902293479512761 : Int) * (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 : Int) = (214189945728475030861968384921009849183009665082379251373028001731028752975415020641 : Int) * 2033719277646679678868021295583064989986625304434264844885660352318819049 * 1266962230938811125553849 := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogP3 * (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (214189945728475030861968384921009849183009665082379251373028001731028752975415020641) (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214189945728475030861968384921009849183009665082379251373028001731028752975415020641 : Int) * 2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 = (214189945728475030861968384921009849183009665082379251373028001731028752975415020641 : Int) * 2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 := rfl
  have hBridge19 : (q11EdgeS002G029082F00LogP3 * (q11EdgeS002G029082F00LogY ^ 2)) = q11EdgeS002G029082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 3 q11EdgeS002G029082F00LogP3 q11EdgeS002G029082F00LogP4 q11EdgeS002G029082F00LogP3_exact hBridge19
theorem q11EdgeS002G029082F00LogP5_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F00LogP5 := by
  have hBridge1 : q11EdgeS002G029082F00LogP5 = N3.frac (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801) (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249) := rfl
  have hBridge2 : q11EdgeS002G029082F00LogP4 = N3.frac (214189945728475030861968384921009849183009665082379251373028001731028752975415020641) (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601) := rfl
  have hBridge3 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt4 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge8 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge10 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge9.trans hBridge8
  have hInt11 : (2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214189945728475030861968384921009849183009665082379251373028001731028752975415020641 : Int) * (680298902293479512761 : Int) * (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 : Int) = (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801 : Int) * 2576645513110504722142352226377470862440051966615307474935442440807107095090924240534545736469601 * 1266962230938811125553849 := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogP4 * (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801) (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801 : Int) * 3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 = (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801 : Int) * 3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 := rfl
  have hBridge19 : (q11EdgeS002G029082F00LogP4 * (q11EdgeS002G029082F00LogY ^ 2)) = q11EdgeS002G029082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 4 q11EdgeS002G029082F00LogP4 q11EdgeS002G029082F00LogP5 q11EdgeS002G029082F00LogP4_exact hBridge19
theorem q11EdgeS002G029082F00LogP6_exact : (q11EdgeS002G029082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F00LogP6 := by
  have hBridge1 : q11EdgeS002G029082F00LogP6 = N3.frac (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561) (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401) := rfl
  have hBridge2 : q11EdgeS002G029082F00LogP5 = N3.frac (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801) (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249) := rfl
  have hBridge3 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hInt4 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge8 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge10 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge9.trans hBridge8
  have hInt11 : (3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145713184961381514540511091081401276582391142221242114684583399612445158184835854534885865451481437899801 : Int) * (680298902293479512761 : Int) * (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 : Int) = (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561 : Int) * 3264512547628962773507552682479679339282579214187816802108016855264588854957605408885072479369538794085027264709077044249 * 1266962230938811125553849 := rfl
  have hBridge15 : (q11EdgeS002G029082F00LogP5 * (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561) (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561 : Int) * 4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 = (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561 : Int) * 4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 := rfl
  have hBridge19 : (q11EdgeS002G029082F00LogP5 * (q11EdgeS002G029082F00LogY ^ 2)) = q11EdgeS002G029082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00LogY ^ 2) 5 q11EdgeS002G029082F00LogP5 q11EdgeS002G029082F00LogP6 q11EdgeS002G029082F00LogP5_exact hBridge19
def q11EdgeS002G029082F00LogPositive : QI := ⟨((584333894045 : Rat) / 274877906944), ((1168667788091 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082F00LogPositive_exact : logPos q11EdgeS002G029082F00LogArgument q11EdgeS002G029082F00LogK = q11EdgeS002G029082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082F00LogArgument q11EdgeS002G029082F00LogK q11EdgeS002G029082F00LogDown q11EdgeS002G029082F00LogUp q11EdgeS002G029082F00LogY q11EdgeS002G029082F00LogH0 q11EdgeS002G029082F00LogP6 q11EdgeS002G029082F00LogPositive
    q11EdgeS002G029082F00LogDown_exact q11EdgeS002G029082F00LogUp_exact q11EdgeS002G029082F00LogY_exact q11EdgeS002G029082F00LogH0_exact q11EdgeS002G029082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00LogDown = N3.frac (575838354069) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G029082F00LogUp = N3.frac (1151676708139) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082F00LogY = N3.frac (26082540181) (1125594167957) := rfl
  have hBridge7 : q11EdgeS002G029082F00LogH0 = N3.frac (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916) (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255) := rfl
  have hBridge8 : q11EdgeS002G029082F00LogP6 = N3.frac (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561) (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (575838354069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575838354068 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1125594167957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1125594167956 rfl
  have hInt15 : (0 : Int) * 1125594167957 ≤ (26082540181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26082540181 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G029082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26082540181 : Int) * (1616223030996578607291660282491235148578509435094245884051613249747506876602662643539397917754254739013473131305460608752916 : Int) * (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) = (42155202147425869998209748904279451543118477373933279792670069664411336213562757171704026246373082514028581247638565312510651870917796 : Int) * 1125594167957 * 1615933711076336572886238577827441272944876711022969317043468343355971483204014677398110877287921703072088496030993136903255 := rfl
  have hBridge21 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0) = N3.frac (42155202147425869998209748904279451543118477373933279792670069664411336213562757171704026246373082514028581247638565312510651870917796) (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (42155202147425869998209748904279451543118477373933279792670069664411336213562757171704026246373082514028581247638565312510651870917796 : Int) * (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) = (84310404294851739996419497808558903086236954747866559585340139328822672427125514343408052492746165028057162495277130625021303741835592 : Int) * 1 * 1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) = N3.frac (84310404294851739996419497808558903086236954747866559585340139328822672427125514343408052492746165028057162495277130625021303741835592) (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4655473349853780809247380699280893152916613654681230622353434680012705995849580553046116060627394145550005619317008698591942775709997819545623103537386998757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26082540181 : Int) * (99128519778914591270326449270280712886885145828160403387492554165618485964889506146233772729623932546062381998971276618860561 : Int) * (4655473349853780809247380699280893152916613654681230622353434680012705995849580553046116060627394145550005619317008698591942775709997819545623103537386998757 : Int) = (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * 1125594167957 * 4136014100271732587334323502408435598362283257148866821785839204303248559150868167157741876124554552794521466539060036825921398424936082005264401 := rfl
  have hBridge31 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) = N3.frac (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541) (4655473349853780809247380699280893152916613654681230622353434680012705995849580553046116060627394145550005619317008698591942775709997819545623103537386998757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1125594167957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (26082540181 : Int) * (26082540181 : Int) * (1266962230938811125553849 : Int) = (680298902293479512761 : Int) * 1125594167957 * 1125594167957 := rfl
  have hBridge36 : (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) = N3.frac (680298902293479512761) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G029082F00LogY ^ 2) = (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogY) := pow_two q11EdgeS002G029082F00LogY
  have hBridge38 : (q11EdgeS002G029082F00LogY ^ 2) = N3.frac (680298902293479512761) (1266962230938811125553849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1266962230938811125553849 - (680298902293479512761 : Int) * 1) * (1266962230938811125553849 : Int) = (1266281932036517646041088 : Int) * 1 * 1266962230938811125553849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2)) = N3.frac (1266281932036517646041088) (1266962230938811125553849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4655473349853780809247380699280893152916613654681230622353434680012705995849580553046116060627394145550005619317008698591942775709997819545623103537386998757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1266962230938811125553849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4652973580458748990756555059663560914981682173036705060241613883189294118823225404322365292462579136756688648566217741725152396655420687999628975766748790784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1266281932036517646041088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * 1266962230938811125553849 * (4652973580458748990756555059663560914981682173036705060241613883189294118823225404322365292462579136756688648566217741725152396655420687999628975766748790784 : Int) = (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * 4655473349853780809247380699280893152916613654681230622353434680012705995849580553046116060627394145550005619317008698591942775709997819545623103537386998757 * (1266281932036517646041088 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))) = N3.frac (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541) (4652973580458748990756555059663560914981682173036705060241613883189294118823225404322365292462579136756688648566217741725152396655420687999628975766748790784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4652973580458748990756555059663560914981682173036705060241613883189294118823225404322365292462579136756688648566217741725152396655420687999628975766748790784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * (2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 : Int) = (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * 1 * 4652973580458748990756555059663560914981682173036705060241613883189294118823225404322365292462579136756688648566217741725152396655420687999628975766748790784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2)))) = N3.frac (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541) (2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G029082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G029082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G029082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G029082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1151676708139 : Int) * 549755813888 - (575838354069 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G029082F00LogUp - q11EdgeS002G029082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1151676708138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (575838354069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1151676708138 : Int) = (1 : Int) * 1099511627776 * (575838354069 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G029082F00LogUp - q11EdgeS002G029082F00LogDown) / q11EdgeS002G029082F00LogDown) = N3.frac (1) (1151676708138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((84310404294851739996419497808558903086236954747866559585340139328822672427125514343408052492746165028057162495277130625021303741835592 : Int) * 2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 - (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * 1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035) * (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) = (539195664854872608461053069487966987800721116946041684195627543033087718505181497354446585918745463216409015472133080367438267723909616620716734476411405447 : Int) * 1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 * 2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) = N3.frac (539195664854872608461053069487966987800721116946041684195627543033087718505181497354446585918745463216409015472133080367438267723909616620716734476411405447) (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G029082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((539195664854872608461053069487966987800721116946041684195627543033087718505181497354446585918745463216409015472133080367438267723909616620716734476411405447 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960) * (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 : Int) = (2358261304256114040578360436310415476194986160718618890399321940165338824550247190454451683382058006882558959183484600656622782692065010499999678088274275143278028198950871 : Int) * 11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogK : Rat) * L2.lo)) = N3.frac (2358261304256114040578360436310415476194986160718618890399321940165338824550247190454451683382058006882558959183484600656622782692065010499999678088274275143278028198950871) (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((84310404294851739996419497808558903086236954747866559585340139328822672427125514343408052492746165028057162495277130625021303741835592 : Int) * 2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 + (2585523600216593063375481446079154823021506323995038242667443056863063088895615099284388839039638269651905711820739423076296404718701541 : Int) * 1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035) * (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) = (539195664854872608486908305490132918434475931406833232425842606273038100931855927923077216807701614209252903862529463063957324842117010851479698523598420857 : Int) * 1818885560992636299669574598025073748342669436669845878733083289141233910704442101287942386564529558095189861480277216816996703330000035 * 2326486790229374495378277529831780457490841086518352530120806941594647059411612702161182646231289568378344324283108870862576198327710343999814487883374395392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) = N3.frac (539195664854872608486908305490132918434475931406833232425842606273038100931855927923077216807701614209252903862529463063957324842117010851479698523598420857) (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1151676708138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((539195664854872608486908305490132918434475931406833232425842606273038100931855927923077216807701614209252903862529463063957324842117010851479698523598420857 : Int) * 1151676708138 + (1 : Int) * 11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960) * (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) = (539195664864973041940975358359826046198193152174018556943771632469103037840275433793379294411848338449319934806392635602098494355158338764520072756815526777 : Int) * 11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 * 1151676708138 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogUp - q11EdgeS002G029082F00LogDown) / q11EdgeS002G029082F00LogDown)) = N3.frac (539195664864973041940975358359826046198193152174018556943771632469103037840275433793379294411848338449319934806392635602098494355158338764520072756815526777) (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G029082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((539195664864973041940975358359826046198193152174018556943771632469103037840275433793379294411848338449319934806392635602098494355158338764520072756815526777 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960) * (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 : Int) = (2358261304257077292981125671326790033292244365958434943752679894737424263019838907274486894409611285401743897521547735685493879445709510775300846649763359052312491825645609 : Int) * 11632433951146872476891387649158902287454205432591762650604034707973235297058063510805913231156447841891721621415544354312880991638551719999072439416871976960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogUp - q11EdgeS002G029082F00LogDown) / q11EdgeS002G029082F00LogDown)) + ((q11EdgeS002G029082F00LogK : Rat) * L2.hi)) = N3.frac (2358261304257077292981125671326790033292244365958434943752679894737424263019838907274486894409611285401743897521547735685493879445709510775300846649763359052312491825645609) (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337335576180 : Int) * 1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 ≤ (2358261304256114040578360436310415476194986160718618890399321940165338824550247190454451683382058006882558959183484600656622782692065010499999678088274275143278028198950871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1046587664382505892337690782839152042701510762026523067083741953906714048171672869052924426825629241389513218358620809854036468833933595068754352026840409564101748662992896 rfl
  have hInt114 : (2358261304256114040578360436310415476194986160718618890399321940165338824550247190454451683382058006882558959183484600656622782692065010499999678088274275143278028198950871 : Int) * 1099511627776 < ((2337335576180 : Int)+1) * 1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62767685267578839421512903794806991975442118126347363920213382470738353662630367985298194248708512086793851554818402402669863529056948296635704527655590435898251337007103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogK : Rat) * L2.lo))) = N3.frac (2337335576180) 1099511627776 := root129_rdn_cert (2337335576180 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337335576182 : Int)-1) * 1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 < (2358261304257077292981125671326790033292244365958434943752679894737424263019838907274486894409611285401743897521547735685493879445709510775300846649763359052312491825645609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996339532055967877015670384322615797826999151240320583231308600176740485260722958555472656945817884779191923096925944875383894597411025381183290749876624234297533696835583 rfl
  have hInt118 : (2358261304257077292981125671326790033292244365958434943752679894737424263019838907274486894409611285401743897521547735685493879445709510775300846649763359052312491825645609 : Int) * 1099511627776 ≤ (2337335576182 : Int) * 1109355349650084731759203686633959034676952880152870431003955336377452401834303237038222621074337753476307069913439212256706332362990543365390056554496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113015817594116854743533302311343236849953728912549847772646736200711916573580278482749964128519868697115146816513267381322437765579517984206765804619375765702466303164416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogUp - q11EdgeS002G029082F00LogDown) / q11EdgeS002G029082F00LogDown)) + ((q11EdgeS002G029082F00LogK : Rat) * L2.hi))) = N3.frac (2337335576182) 1099511627776 := root129_rup_cert (2337335576182 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G029082F00LogPositive.lo = N3.frac (584333894045) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G029082F00LogPositive.hi = N3.frac (1168667788091) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337335576180 : Int) * 274877906944 = (584333894045 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogK : Rat) * L2.lo))) = q11EdgeS002G029082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337335576182 : Int) * 549755813888 = (1168667788091 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G029082F00LogY * q11EdgeS002G029082F00LogP6) / ((1 : Rat) - (q11EdgeS002G029082F00LogY ^ 2))))) + ((q11EdgeS002G029082F00LogUp - q11EdgeS002G029082F00LogDown) / q11EdgeS002G029082F00LogDown)) + ((q11EdgeS002G029082F00LogK : Rat) * L2.hi))) = q11EdgeS002G029082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G029082F00LogValue : QI := ⟨((584333894045 : Rat) / 274877906944), ((1168667788091 : Rat) / 549755813888)⟩
theorem q11EdgeS002G029082F00LogValue_exact : logI q11EdgeS002G029082F00LogArgument = q11EdgeS002G029082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082F00LogArgument q11EdgeS002G029082F00LogK q11EdgeS002G029082F00LogPositive q11EdgeS002G029082F00LogValue q11EdgeS002G029082F00LogK_exact q11EdgeS002G029082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00LogArgument = N3.frac (3242012451849099410360073174034506922921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (3242012451849099410360073174034506922921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242012451849099410360073174034506922920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F00LogPositive.lo = N3.frac (584333894045) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G029082F00LogPositive.hi = N3.frac (1168667788091) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G029082F00LogValue.lo = N3.frac (584333894045) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G029082F00LogValue.hi = N3.frac (1168667788091) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (584333894045 : Int) * 274877906944 = (584333894045 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G029082F00LogPositive.lo = q11EdgeS002G029082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1168667788091 : Int) * 549755813888 = (1168667788091 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G029082F00LogPositive.hi = q11EdgeS002G029082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082F00AtanMagnitude : Rat := ((56814042628201163661 : Rat) / 3765237321875000000)
def q11EdgeS002G029082F00AtanReduced : Rat := ((3765237321875000000 : Rat) / 56814042628201163661)
def q11EdgeS002G029082F00AtanRatio : Rat := ((3765237321875000000 : Rat) / 56814042628201163661)
def q11EdgeS002G029082F00AtanDown : Rat := ((72867939425 : Rat) / 1099511627776)
def q11EdgeS002G029082F00AtanUp : Rat := ((36433969713 : Rat) / 549755813888)
def q11EdgeS002G029082F00AtanIndex : Nat := 0
theorem q11EdgeS002G029082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082F00AtanArgument = q11EdgeS002G029082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082F00AtanArgument = N3.frac (56814042628201163661) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (56814042628201163661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56814042628201163661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082F00AtanMagnitude = N3.frac (56814042628201163661) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56814042628201163661 : Int) * 3765237321875000000 = (56814042628201163661 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082F00AtanArgument = q11EdgeS002G029082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082F00AtanMagnitude = q11EdgeS002G029082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G029082F00AtanMagnitude = N3.frac (56814042628201163661) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (56814042628201163661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53048805306326163660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (56814042628201163661 : Int) = (3765237321875000000 : Int) * 1 * (56814042628201163661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082F00AtanMagnitude) = N3.frac (3765237321875000000) (56814042628201163661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082F00AtanReduced = N3.frac (3765237321875000000) (56814042628201163661) := rfl
  have hInt14 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 56814042628201163661 = (3765237321875000000 : Int) * 56814042628201163661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082F00AtanMagnitude) = q11EdgeS002G029082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082F00AtanIndex_exact : atIdx q11EdgeS002G029082F00AtanReduced = q11EdgeS002G029082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G029082F00AtanReduced = N3.frac (3765237321875000000) (56814042628201163661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (56814042628201163661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56814042628201163660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 56814042628201163661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26692144053201163660 rfl
  have hBridge13 : q11EdgeS002G029082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082F00AtanIndex]
theorem q11EdgeS002G029082F00AtanRatio_exact : (q11EdgeS002G029082F00AtanReduced - (q11EdgeS002G029082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082F00AtanReduced * ((q11EdgeS002G029082F00AtanIndex : Rat) / 4)) = q11EdgeS002G029082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G029082F00AtanReduced = N3.frac (3765237321875000000) (56814042628201163661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 56814042628201163661) * (56814042628201163661 : Int) = (3765237321875000000 : Int) * 56814042628201163661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082F00AtanReduced - ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (56814042628201163661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56814042628201163661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082F00AtanReduced * ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082F00AtanReduced * ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (56814042628201163661 : Int) = (3765237321875000000 : Int) * 56814042628201163661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F00AtanReduced - ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F00AtanReduced * ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (56814042628201163661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082F00AtanRatio = N3.frac (3765237321875000000) (56814042628201163661) := rfl
  have hInt35 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56814042628201163661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 56814042628201163661 = (3765237321875000000 : Int) * 56814042628201163661 := rfl
  have hBridge38 : ((q11EdgeS002G029082F00AtanReduced - ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F00AtanReduced * ((q11EdgeS002G029082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082F00AtanDown_exact : rdn q11EdgeS002G029082F00AtanRatio = q11EdgeS002G029082F00AtanDown := by
  have hBridge1 : q11EdgeS002G029082F00AtanRatio = N3.frac (3765237321875000000) (56814042628201163661) := rfl
  have hInt2 : 0 < (56814042628201163661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72867939425 : Int) * 56814042628201163661 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16597912035740765075 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((72867939425 : Int)+1) * 56814042628201163661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40216130592460398585 rfl
  have hBridge5 : (rdn q11EdgeS002G029082F00AtanRatio) = N3.frac (72867939425) 1099511627776 := root129_rdn_cert (72867939425 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72867939425 : Int) * 1099511627776 = (72867939425 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082F00AtanRatio) = q11EdgeS002G029082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082F00AtanUp_exact : rup q11EdgeS002G029082F00AtanRatio = q11EdgeS002G029082F00AtanUp := by
  have hBridge1 : q11EdgeS002G029082F00AtanRatio = N3.frac (3765237321875000000) (56814042628201163661) := rfl
  have hInt2 : 0 < (56814042628201163661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72867939426 : Int)-1) * 56814042628201163661 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16597912035740765074 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (72867939426 : Int) * 56814042628201163661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40216130592460398586 rfl
  have hBridge5 : (rup q11EdgeS002G029082F00AtanRatio) = N3.frac (72867939426) 1099511627776 := root129_rup_cert (72867939426 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F00AtanUp = N3.frac (36433969713) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72867939426 : Int) * 549755813888 = (36433969713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082F00AtanRatio) = q11EdgeS002G029082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082F00AtanH0 : Rat := ((1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G029082F00AtanH1 : Rat := ((492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G029082F00AtanH2 : Rat := ((1220596797505883360548993360755312558704184667084448111150398666078957157893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G029082F00AtanH3 : Rat := ((144196169293524681492485791378344090263237228983999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G029082F00AtanH4 : Rat := ((13250396386396511697792311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F00AtanP1 : Rat := ((5309736596045469330625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082F00AtanP2 : Rat := ((28193302719384527553632439565027485562890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082F00AtanP3 : Rat := ((149699011212504275150450923771030297653449577036083988058837890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082F00AtanP4 : Rat := ((794862318226854996407859614870087720746075793230113224415658659491323664502105712890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082F00AtanP5 : Rat := ((4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082F00AtanP6 : Rat := ((22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082F00AtanH6_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 6 0 = q11EdgeS002G029082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082F00AtanH5_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 5 1 = q11EdgeS002G029082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5309736596045469330625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH6)) = q11EdgeS002G029082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F00AtanDown ^ 2) 5 0 q11EdgeS002G029082F00AtanH6 q11EdgeS002G029082F00AtanH5 q11EdgeS002G029082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_571d97eab5e43ac6 : q11EdgeS002G029082F00AtanH4 = N3.frac (13250396386396511697792311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanH4_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 4 2 = q11EdgeS002G029082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH4 = N3.frac (13250396386396511697792311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_571d97eab5e43ac6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5309736596045469330625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5309736596045469330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH5) = N3.frac (-5309736596045469330625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5309736596045469330625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13250396386396511697792311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH5)) = N3.frac (13250396386396511697792311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13250396386396511697792311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13250396386396511697792311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH5)) = q11EdgeS002G029082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F00AtanDown ^ 2) 4 1 q11EdgeS002G029082F00AtanH5 q11EdgeS002G029082F00AtanH4 q11EdgeS002G029082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f486af41eeb1f48 : q11EdgeS002G029082F00AtanH3 = N3.frac (144196169293524681492485791378344090263237228983999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanH3_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 3 3 = q11EdgeS002G029082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH3 = N3.frac (144196169293524681492485791378344090263237228983999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f486af41eeb1f48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F00AtanH4 = N3.frac (13250396386396511697792311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_571d97eab5e43ac6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5309736596045469330625 : Int) * (13250396386396511697792311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-70356114604958201382715294366846954671441824375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH4) = N3.frac (-70356114604958201382715294366846954671441824375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-70356114604958201382715294366846954671441824375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144196169293524681492485791378344090263237228983999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH4)) = N3.frac (144196169293524681492485791378344090263237228983999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144196169293524681492485791378344090263237228983999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144196169293524681492485791378344090263237228983999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH4)) = q11EdgeS002G029082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F00AtanDown ^ 2) 3 2 q11EdgeS002G029082F00AtanH4 q11EdgeS002G029082F00AtanH3 q11EdgeS002G029082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8262b28dd681c29 : q11EdgeS002G029082F00AtanH2 = N3.frac (1220596797505883360548993360755312558704184667084448111150398666078957157893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanH2_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 2 4 = q11EdgeS002G029082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH2 = N3.frac (1220596797505883360548993360755312558704184667084448111150398666078957157893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8262b28dd681c29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F00AtanH3 = N3.frac (144196169293524681492485791378344090263237228983999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f486af41eeb1f48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5309736596045469330625 : Int) * (144196169293524681492485791378344090263237228983999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-765643677107395970446361451905994552852334690071165365574886283365669375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH3) = N3.frac (-765643677107395970446361451905994552852334690071165365574886283365669375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-765643677107395970446361451905994552852334690071165365574886283365669375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220596797505883360548993360755312558704184667084448111150398666078957157893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH3)) = N3.frac (1220596797505883360548993360755312558704184667084448111150398666078957157893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220596797505883360548993360755312558704184667084448111150398666078957157893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220596797505883360548993360755312558704184667084448111150398666078957157893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH3)) = q11EdgeS002G029082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F00AtanDown ^ 2) 2 3 q11EdgeS002G029082F00AtanH3 q11EdgeS002G029082F00AtanH2 q11EdgeS002G029082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80aec0cc9be83314 : q11EdgeS002G029082F00AtanH1 = N3.frac (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanH1_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 1 5 = q11EdgeS002G029082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH1 = N3.frac (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80aec0cc9be83314
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F00AtanH2 = N3.frac (1220596797505883360548993360755312558704184667084448111150398666078957157893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8262b28dd681c29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5309736596045469330625 : Int) * (1220596797505883360548993360755312558704184667084448111150398666078957157893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1296209496946578024832012776893400311000224174323461210487413156646115374565823085519089429074625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH2) = N3.frac (-1296209496946578024832012776893400311000224174323461210487413156646115374565823085519089429074625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1296209496946578024832012776893400311000224174323461210487413156646115374565823085519089429074625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH2)) = N3.frac (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH2)) = q11EdgeS002G029082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F00AtanDown ^ 2) 1 4 q11EdgeS002G029082F00AtanH2 q11EdgeS002G029082F00AtanH1 q11EdgeS002G029082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_94d6f688279b950b : q11EdgeS002G029082F00AtanH0 = N3.frac (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanH0_exact : hsum (-q11EdgeS002G029082F00AtanDown ^ 2) 0 6 = q11EdgeS002G029082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge8 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (-5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F00AtanH0 = N3.frac (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94d6f688279b950b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F00AtanH1 = N3.frac (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80aec0cc9be83314
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5309736596045469330625 : Int) * (492116795800783651008418001348273138162224520490063328647279198250286641280762143969785152653274431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2613010560192056298532270809285899595865234048306545602083678311296537318570314271401204690676683756627984707091997749375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH1) = N3.frac (-2613010560192056298532270809285899595865234048306545602083678311296537318570314271401204690676683756627984707091997749375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2613010560192056298532270809285899595865234048306545602083678311296537318570314271401204690676683756627984707091997749375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH1)) = N3.frac (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F00AtanDown ^ 2)) * q11EdgeS002G029082F00AtanH1)) = q11EdgeS002G029082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F00AtanDown ^ 2) 0 5 q11EdgeS002G029082F00AtanH1 q11EdgeS002G029082F00AtanH0 q11EdgeS002G029082F00AtanH1_exact hBridge33
theorem q11EdgeS002G029082F00AtanP0_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_995b07a1b144fc67 : q11EdgeS002G029082F00AtanP1 = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanP1_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP1 = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_995b07a1b144fc67
  have hBridge2 : q11EdgeS002G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge10 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5309736596045469330625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00AtanP0 * (q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5309736596045469330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5309736596045469330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F00AtanP0 * (q11EdgeS002G029082F00AtanDown ^ 2)) = q11EdgeS002G029082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00AtanDown ^ 2) 0 q11EdgeS002G029082F00AtanP0 q11EdgeS002G029082F00AtanP1 q11EdgeS002G029082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2738d31f141c330e : q11EdgeS002G029082F00AtanP2 = N3.frac (28193302719384527553632439565027485562890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanP2_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP2 = N3.frac (28193302719384527553632439565027485562890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2738d31f141c330e
  have hBridge2 : q11EdgeS002G029082F00AtanP1 = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_995b07a1b144fc67
  have hBridge3 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge10 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5309736596045469330625 : Int) * (5309736596045469330625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28193302719384527553632439565027485562890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00AtanP1 * (q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (28193302719384527553632439565027485562890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28193302719384527553632439565027485562890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28193302719384527553632439565027485562890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F00AtanP1 * (q11EdgeS002G029082F00AtanDown ^ 2)) = q11EdgeS002G029082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00AtanDown ^ 2) 1 q11EdgeS002G029082F00AtanP1 q11EdgeS002G029082F00AtanP2 q11EdgeS002G029082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_76a9ce40b5ce412a : q11EdgeS002G029082F00AtanP3 = N3.frac (149699011212504275150450923771030297653449577036083988058837890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanP3_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP3 = N3.frac (149699011212504275150450923771030297653449577036083988058837890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76a9ce40b5ce412a
  have hBridge2 : q11EdgeS002G029082F00AtanP2 = N3.frac (28193302719384527553632439565027485562890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2738d31f141c330e
  have hBridge3 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge10 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28193302719384527553632439565027485562890625 : Int) * (5309736596045469330625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (149699011212504275150450923771030297653449577036083988058837890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00AtanP2 * (q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (149699011212504275150450923771030297653449577036083988058837890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149699011212504275150450923771030297653449577036083988058837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (149699011212504275150450923771030297653449577036083988058837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F00AtanP2 * (q11EdgeS002G029082F00AtanDown ^ 2)) = q11EdgeS002G029082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00AtanDown ^ 2) 2 q11EdgeS002G029082F00AtanP2 q11EdgeS002G029082F00AtanP3 q11EdgeS002G029082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ab343888c6c04c3 : q11EdgeS002G029082F00AtanP4 = N3.frac (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanP4_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP4 = N3.frac (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ab343888c6c04c3
  have hBridge2 : q11EdgeS002G029082F00AtanP3 = N3.frac (149699011212504275150450923771030297653449577036083988058837890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76a9ce40b5ce412a
  have hBridge3 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge10 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149699011212504275150450923771030297653449577036083988058837890625 : Int) * (5309736596045469330625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00AtanP3 * (q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F00AtanP3 * (q11EdgeS002G029082F00AtanDown ^ 2)) = q11EdgeS002G029082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00AtanDown ^ 2) 3 q11EdgeS002G029082F00AtanP3 q11EdgeS002G029082F00AtanP4 q11EdgeS002G029082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b86efff06db2a4d5 : q11EdgeS002G029082F00AtanP5 = N3.frac (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanP5_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP5 = N3.frac (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b86efff06db2a4d5
  have hBridge2 : q11EdgeS002G029082F00AtanP4 = N3.frac (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ab343888c6c04c3
  have hBridge3 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge10 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (794862318226854996407859614870087720746075793230113224415658659491323664502105712890625 : Int) * (5309736596045469330625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00AtanP4 * (q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F00AtanP4 * (q11EdgeS002G029082F00AtanDown ^ 2)) = q11EdgeS002G029082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00AtanDown ^ 2) 4 q11EdgeS002G029082F00AtanP4 q11EdgeS002G029082F00AtanP5 q11EdgeS002G029082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d737e7bd74ee40e : q11EdgeS002G029082F00AtanP6 = N3.frac (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanP6_exact : (q11EdgeS002G029082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G029082F00AtanP6 = N3.frac (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d737e7bd74ee40e
  have hBridge2 : q11EdgeS002G029082F00AtanP5 = N3.frac (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b86efff06db2a4d5
  have hBridge3 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72867939425 : Int) * (72867939425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5309736596045469330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F00AtanDown ^ 2) = (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanDown) := pow_two q11EdgeS002G029082F00AtanDown
  have hBridge10 : (q11EdgeS002G029082F00AtanDown ^ 2) = N3.frac (5309736596045469330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4220509539906671661961071572691772712752780247701017228817072654652524411903212112816153328480625152587890625 : Int) * (5309736596045469330625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F00AtanP5 * (q11EdgeS002G029082F00AtanDown ^ 2)) = N3.frac (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F00AtanP5 * (q11EdgeS002G029082F00AtanDown ^ 2)) = q11EdgeS002G029082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F00AtanDown ^ 2) 5 q11EdgeS002G029082F00AtanP5 q11EdgeS002G029082F00AtanP6 q11EdgeS002G029082F00AtanP5_exact hBridge19
def q11EdgeS002G029082F00AtanSeries : QI := ⟨((2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Rat) / (9009 * 2 ^ 520)), ((2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G029082F00AtanShifted : QI := ⟨((2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Rat) / (9009 * 2 ^ 520)), ((2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G029082F00AtanPositive : QI := ⟨((4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G029082F00AtanValue : QI := ⟨((1654347287861 : Rat) / 1099511627776), ((1654347287863 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bbfb29a7803fbea2 : q11EdgeS002G029082F00AtanSeries.lo = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3af7ada7ff7243e : q11EdgeS002G029082F00AtanSeries.hi = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanSeries_exact : atser q11EdgeS002G029082F00AtanRatio = q11EdgeS002G029082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082F00AtanRatio q11EdgeS002G029082F00AtanDown q11EdgeS002G029082F00AtanUp q11EdgeS002G029082F00AtanH0 q11EdgeS002G029082F00AtanP6 q11EdgeS002G029082F00AtanSeries
    q11EdgeS002G029082F00AtanDown_exact q11EdgeS002G029082F00AtanUp_exact q11EdgeS002G029082F00AtanH0_exact q11EdgeS002G029082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00AtanDown = N3.frac (72867939425) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082F00AtanUp = N3.frac (36433969713) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G029082F00AtanH0 = N3.frac (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94d6f688279b950b
  have hBridge7 : q11EdgeS002G029082F00AtanP6 = N3.frac (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d737e7bd74ee40e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72867939425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72867939425 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (72867939425 : Int) * (1786886154954035596333019715388801329314620880382345348789563255771372264739100633606943025132458833428452913470022015160193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (130206712098561829492888232748281915587857271078540911715028392393754135836133848398649843614778262875570671970198330754109375195309025 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanH0) = N3.frac (130206712098561829492888232748281915587857271078540911715028392393754135836133848398649843614778262875570671970198330754109375195309025) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72867939425 : Int) * (22409793958001480691746825942337806000235644116657545365247203412525283287844905442346120785237926925187386731977522373199462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) = N3.frac (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) / (13 : Rat)) = N3.frac (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((130206712098561829492888232748281915587857271078540911715028392393754135836133848398649843614778262875570671970198330754109375195309025 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanH0) - ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) / (13 : Rat))) = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((130206712098561829492888232748281915587857271078540911715028392393754135836133848398649843614778262875570671970198330754109375195309025 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1632955508658382889106514810202289790512572451218459649144022718414545628899647408567729959262450693397131003159786810751880705356597900390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2046333329860039993360403245754911028539732659305307127149863832268949419734410978212875710274458076888355943325105990932394839497083719541459606151777619202325 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanH0) + ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) / (13 : Rat))) = N3.frac (2046333329860039993360403245754911028539732659305307127149863832268949419734410978212875710274458076888355943325105990932394839497083719541459606151777619202325) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36433969713 : Int) * 1099511627776 - (72867939425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G029082F00AtanUp - q11EdgeS002G029082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2046333329860039993360403245754911028539732659305307127149863832268949419734410978212875710274458076888355943325105990932394839497083719541459606151777619202325 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanH0) + ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F00AtanUp - q11EdgeS002G029082F00AtanDown)) = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082F00AtanSeries.lo = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbfb29a7803fbea2
  have hBridge52 : q11EdgeS002G029082F00AtanSeries.hi = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3af7ada7ff7243e
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanH0) - ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) / (13 : Rat))) = q11EdgeS002G029082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanH0) + ((q11EdgeS002G029082F00AtanDown * q11EdgeS002G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F00AtanUp - q11EdgeS002G029082F00AtanDown)) = q11EdgeS002G029082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8572c2e572b41dba : q11EdgeS002G029082F00AtanShifted.lo = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0b50a1503670795 : q11EdgeS002G029082F00AtanShifted.hi = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanShifted_exact : atanS q11EdgeS002G029082F00AtanReduced = q11EdgeS002G029082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082F00AtanReduced q11EdgeS002G029082F00AtanRatio q11EdgeS002G029082F00AtanIndex q11EdgeS002G029082F00AtanSeries q11EdgeS002G029082F00AtanShifted
    q11EdgeS002G029082F00AtanIndex_exact q11EdgeS002G029082F00AtanRatio_exact q11EdgeS002G029082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00AtanSeries.lo = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbfb29a7803fbea2
  have hBridge5 : q11EdgeS002G029082F00AtanSeries.hi = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3af7ada7ff7243e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082F00AtanSeries.lo) = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082F00AtanSeries.hi) = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082F00AtanShifted.lo = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8572c2e572b41dba
  have hBridge17 : q11EdgeS002G029082F00AtanShifted.hi = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0b50a1503670795
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082F00AtanSeries.lo) = q11EdgeS002G029082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082F00AtanSeries.hi) = q11EdgeS002G029082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1ba0588ec5916b5c : q11EdgeS002G029082F00AtanPositive.lo = N3.frac (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c7b20573d9dbf22 : q11EdgeS002G029082F00AtanPositive.hi = N3.frac (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F00AtanPositive_exact : atanP q11EdgeS002G029082F00AtanMagnitude = q11EdgeS002G029082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082F00AtanMagnitude q11EdgeS002G029082F00AtanReduced q11EdgeS002G029082F00AtanShifted q11EdgeS002G029082F00AtanPositive
    q11EdgeS002G029082F00AtanReduced_exact q11EdgeS002G029082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00AtanMagnitude = N3.frac (56814042628201163661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (56814042628201163661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53048805306326163660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082F00AtanShifted.lo = N3.frac (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8572c2e572b41dba
  have hBridge24 : q11EdgeS002G029082F00AtanShifted.hi = N3.frac (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0b50a1503670795
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2046333329888163826050200019767427837982939294553796247817132557367039564783675952207902978746121914570854942493284871754867591762748810354354314314101987397909 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F00AtanShifted.hi) = N3.frac (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2046333329860037730084068245236226726910205718931657476724446443483875706118923255652634055363149802014632405568444942508824460032564017434801981907087677796075 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F00AtanShifted.lo) = N3.frac (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082F00AtanPositive.lo = N3.frac (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ba0588ec5916b5c
  have hBridge46 : q11EdgeS002G029082F00AtanPositive.hi = N3.frac (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c7b20573d9dbf22
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F00AtanShifted.hi) = q11EdgeS002G029082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F00AtanShifted.lo) = q11EdgeS002G029082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082F00AtanValue_exact : atanI q11EdgeS002G029082F00AtanArgument = q11EdgeS002G029082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082F00AtanArgument q11EdgeS002G029082F00AtanMagnitude q11EdgeS002G029082F00AtanPositive q11EdgeS002G029082F00AtanValue
    q11EdgeS002G029082F00AtanMagnitude_exact q11EdgeS002G029082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00AtanArgument = N3.frac (56814042628201163661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (56814042628201163661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56814042628201163661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F00AtanPositive.lo = N3.frac (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ba0588ec5916b5c
  have hBridge10 : q11EdgeS002G029082F00AtanPositive.hi = N3.frac (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c7b20573d9dbf22
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654347287861 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1509804396999964366565302067640298759876083598516108282873709606524555480515823694663264045682480470621894540635405312425304322728400957854187827931611019200112748749737951232 rfl
  have hInt13 : (4437121041740057395137450321588301493336060961728016986552271454294118198904903363033632297676524376332677110338379358376859038152414252566608827142562322611092442167864749307 : Int) * 1099511627776 < ((1654347287861 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1439193201653669844129580530231685316355889220764088785971787586993251456665147611831073980493926584555339273095113555546899503693787192747555842573657819199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G029082F00AtanPositive.lo) = N3.frac (1654347287861) 1099511627776 := root129_rdn_cert (1654347287861 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654347287863 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1510041734936875066969155579284639429097293409587195204656241818373803679112636954399036298563128719738737184640233727723081336013456765411767086290922104505878453218101428223 rfl
  have hInt17 : (4437121041742739708686563040154384711755938341752874455140970506192181997308437250879127075330318266426495096486416080508637687282615537027124174850476477399310244077519999749 : Int) * 1099511627776 ≤ (1654347287863 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1438955863716759143725727018587344647134679409693001864189255375144003258068334352095301727613278335438496629090285140249122490408731385189976584214346733894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G029082F00AtanPositive.hi) = N3.frac (1654347287863) 1099511627776 := root129_rup_cert (1654347287863 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082F00AtanValue.lo = N3.frac (1654347287861) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G029082F00AtanValue.hi = N3.frac (1654347287863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654347287861 : Int) * 1099511627776 = (1654347287861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082F00AtanPositive.lo) = q11EdgeS002G029082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654347287863 : Int) * 1099511627776 = (1654347287863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082F00AtanPositive.hi) = q11EdgeS002G029082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082F00 : EV := ⟨⟨((516432338899 : Rat) / 1099511627776), ((516432338903 : Rat) / 1099511627776)⟩, ⟨((584333894045 : Rat) / 549755813888), ((1168667788091 : Rat) / 1099511627776)⟩, ⟨((1654347287861 : Rat) / 1099511627776), ((1654347287863 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G029082F00AtU_exact : edge q11EdgeS002G029082F00U q11EdgeS002G029082Y = q11EdgeS002G029082F00 := by
  refine q11Edge082_exact q11EdgeS002G029082F00U q11EdgeS002G029082Y q11EdgeS002G029082F00LogArgument q11EdgeS002G029082F00AtanArgument q11EdgeS002G029082F00LogValue q11EdgeS002G029082F00AtanValue q11EdgeS002G029082F00
    q11EdgeS002G029082F00LogArgument_exact q11EdgeS002G029082F00AtanArgument_exact q11EdgeS002G029082F00LogValue_exact q11EdgeS002G029082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F00U = N3.frac (56814042628201163661) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (56814042628201163661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56814042628201163661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082F00LogValue.lo = N3.frac (584333894045) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G029082F00LogValue.hi = N3.frac (1168667788091) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (584333894045 : Int) * (549755813888 : Int) = (584333894045 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) = N3.frac (584333894045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1168667788091 : Int) * (1099511627776 : Int) = (1168667788091 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) = N3.frac (1168667788091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082F00AtanValue.lo = N3.frac (1654347287861) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G029082F00AtanValue.hi = N3.frac (1654347287863) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((584333894045 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34578080157 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) - (1 : Rat)) = N3.frac (34578080157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56814042628201163661 : Int) * (34578080157 : Int) * (10813512787164829359181660160000 : Int) = (1964520520041154785790733574777 : Int) * 19669665174960445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) - (1 : Rat))) = N3.frac (1964520520041154785790733574777) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (1654347287861 : Int) * (540675639358241467959083008 : Int) = (155725253789923033431484375 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.lo) = N3.frac (155725253789923033431484375) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1964520520041154785790733574777 : Int) * 540675639358241467959083008 + (155725253789923033431484375 : Int) * 10813512787164829359181660160000) * (10813512787164829359181660160000 : Int) = (5079025595839615454420421074777 : Int) * 10813512787164829359181660160000 * 540675639358241467959083008 := rfl
  have hBridge57 : ((q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.lo)) = N3.frac (5079025595839615454420421074777) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1168667788091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (69156160315 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) - (1 : Rat)) = N3.frac (69156160315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4325405114865931743672664064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (56814042628201163661 : Int) * (69156160315 : Int) * (4325405114865931743672664064000 : Int) = (785808208027824722841933662643 : Int) * 19669665174960445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) - (1 : Rat))) = N3.frac (785808208027824722841933662643) (4325405114865931743672664064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (1654347287863 : Int) * (540675639358241467959083008 : Int) = (155725253790111295297578125 : Int) * 3933933034992089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.hi) = N3.frac (155725253790111295297578125) (540675639358241467959083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4325405114865931743672664064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540675639358241467959083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4325405114865931743672664064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((785808208027824722841933662643 : Int) * 540675639358241467959083008 + (155725253790111295297578125 : Int) * 4325405114865931743672664064000) * (4325405114865931743672664064000 : Int) = (2031610238348715085222558662643 : Int) * 4325405114865931743672664064000 * 540675639358241467959083008 := rfl
  have hBridge77 : ((q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.hi)) = N3.frac (2031610238348715085222558662643) (4325405114865931743672664064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10813512787164829359181660160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (516432338899 : Int) * 10813512787164829359181660160000 ≤ (5079025595839615454420421074777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7806668721274993528828122365952 rfl
  have hInt80 : (5079025595839615454420421074777 : Int) * 1099511627776 < ((516432338899 : Int)+1) * 10813512787164829359181660160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006844065889835830353537794047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.lo))) = N3.frac (516432338899) 1099511627776 := root129_rdn_cert (516432338899 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4325405114865931743672664064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((516432338903 : Int)-1) * 4325405114865931743672664064000 < (2031610238348715085222558662643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4295961128740996345409954643967 rfl
  have hInt84 : (2031610238348715085222558662643 : Int) * 1099511627776 ≤ (516432338903 : Int) * 4325405114865931743672664064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29443986124935398262709420032 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.hi))) = N3.frac (516432338903) 1099511627776 := root129_rup_cert (516432338903 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082F00.g.lo = N3.frac (516432338899) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (516432338899 : Int) * 1099511627776 = (516432338899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.lo))) = q11EdgeS002G029082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082F00.g.hi = N3.frac (516432338903) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (516432338903 : Int) * 1099511627776 = (516432338903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F00AtanValue.hi))) = q11EdgeS002G029082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082F00.l.lo = N3.frac (584333894045) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (584333894045 : Int) * 549755813888 = (584333894045 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.lo) = q11EdgeS002G029082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082F00.l.hi = N3.frac (1168667788091) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1168667788091 : Int) * 1099511627776 = (1168667788091 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F00LogValue.hi) = q11EdgeS002G029082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082F00.a.lo = N3.frac (1654347287861) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654347287861 : Int) * 1099511627776 = (1654347287861 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G029082F00AtanValue.lo = q11EdgeS002G029082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082F00.a.hi = N3.frac (1654347287863) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654347287863 : Int) * 1099511627776 = (1654347287863 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G029082F00AtanValue.hi = q11EdgeS002G029082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082F00_exact : edge (q11EdgeS002G029082X + frequencyEdge 0) q11EdgeS002G029082Y = q11EdgeS002G029082F00 := by
  rw [q11EdgeS002G029082F00U_exact]
  exact q11EdgeS002G029082F00AtU_exact

end Li2Lean.P0.Q11Data
end
