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
def q11EdgeS002G029082F02U : Rat := ((96153372978122053661 : Rat) / 19669665174960445000)
def q11EdgeS002G029082F02LogArgument : Rat := ((9259648147159892753216457267012163502921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082F02AtanArgument : Rat := ((96153372978122053661 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082F02U_exact : q11EdgeS002G029082X + frequencyEdge 2 = q11EdgeS002G029082F02U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 2 + (5 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (96153372978122053661 : Int) * 19669665174960445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G029082X + frequencyEdge 2) = N3.frac (96153372978122053661) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082F02U = N3.frac (96153372978122053661) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (96153372978122053661 : Int) * 19669665174960445000 = (96153372978122053661 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X + frequencyEdge 2) = q11EdgeS002G029082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082F02LogArgument_exact : q11EdgeS002G029082F02U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082F02LogArgument := by
  have hBridge1 : q11EdgeS002G029082F02U = N3.frac (96153372978122053661) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96153372978122053661 : Int) * (96153372978122053661 : Int) * (386895728095051713413007314598025000000 : Int) = (9245471135069852330862941642012163502921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082F02U * q11EdgeS002G029082F02U) = N3.frac (9245471135069852330862941642012163502921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02U ^ 2) = (q11EdgeS002G029082F02U * q11EdgeS002G029082F02U) := pow_two q11EdgeS002G029082F02U
  have hBridge8 : (q11EdgeS002G029082F02U ^ 2) = N3.frac (9245471135069852330862941642012163502921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9245471135069852330862941642012163502921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (9259648147159892753216457267012163502921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082F02U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (9259648147159892753216457267012163502921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082F02LogArgument = N3.frac (9259648147159892753216457267012163502921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9259648147159892753216457267012163502921 : Int) * 386895728095051713413007314598025000000 = (9259648147159892753216457267012163502921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082F02U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082F02AtanArgument_exact : q11EdgeS002G029082F02U / q11EdgeS002G029082Y = q11EdgeS002G029082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G029082F02U = N3.frac (96153372978122053661) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96153372978122053661 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (96153372978122053661 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082F02U / q11EdgeS002G029082Y) = N3.frac (96153372978122053661) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082F02AtanArgument = N3.frac (96153372978122053661) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96153372978122053661 : Int) * 3765237321875000000 = (96153372978122053661 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082F02U / q11EdgeS002G029082Y) = q11EdgeS002G029082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082F02LogK : Int := 5
def q11EdgeS002G029082F02LogDown : Rat := ((822338073575 : Rat) / 1099511627776)
def q11EdgeS002G029082F02LogUp : Rat := ((102792259197 : Rat) / 137438953472)
def q11EdgeS002G029082F02LogY : Rat := ((-277173554201 : Rat) / 1921849701351)
theorem q11EdgeS002G029082F02LogK_exact : logRed q11EdgeS002G029082F02LogArgument = q11EdgeS002G029082F02LogK := by
  have hBridge1 : q11EdgeS002G029082F02LogArgument = N3.frac (9259648147159892753216457267012163502921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-129052089895153478322213598359049304519 : Int) * 9259648147159892753216457267012163502921 + (3088627912663823593820159479627904299595 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082F02LogArgument.num = (9259648147159892753216457267012163502921 : Int) ∧ q11EdgeS002G029082F02LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (-129052089895153478322213598359049304519) (3088627912663823593820159479627904299595) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9259648147159892753216457267012163502921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9259648147159892753216457267012163502921 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9259648147159892753216457267012163502921 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6190331649520827414608117033568400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9259648147159892753216457267012163502921 : Int) * 1 * (6190331649520827414608117033568400000000 : Int) = (9259648147159892753216457267012163502921 : Int) * 386895728095051713413007314598025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082F02LogArgument / pow2z (4 : Int)) = N3.frac (9259648147159892753216457267012163502921) (6190331649520827414608117033568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6190331649520827414608117033568400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6190331649520827414608117033568399999999 rfl
  have hInt41 : (4 : Int) * 6190331649520827414608117033568400000000 < (9259648147159892753216457267012163502921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3017617843396368601216903666762890508762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 128 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G029082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9259648147159892753216457267012163502921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G029082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G029082F02LogDown_exact : rdn (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK) = q11EdgeS002G029082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogArgument = N3.frac (9259648147159892753216457267012163502921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12380663299041654829216234067136800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9259648147159892753216457267012163502921 : Int) * 1 * (12380663299041654829216234067136800000000 : Int) = (9259648147159892753216457267012163502921 : Int) * 386895728095051713413007314598025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK) = N3.frac (9259648147159892753216457267012163502921) (12380663299041654829216234067136800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12380663299041654829216234067136800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822338073575 : Int) * 12380663299041654829216234067136800000000 ≤ (9259648147159892753216457267012163502921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2177496492839639438924833098066840733696 rfl
  have hInt18 : (9259648147159892753216457267012163502921 : Int) * 1099511627776 < ((822338073575 : Int)+1) * 12380663299041654829216234067136800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10203166806202015390291400969069959266303 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK)) = N3.frac (822338073575) 1099511627776 := root129_rdn_cert (822338073575 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F02LogDown = N3.frac (822338073575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822338073575 : Int) * 1099511627776 = (822338073575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK)) = q11EdgeS002G029082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F02LogUp_exact : rup (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK) = q11EdgeS002G029082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogArgument = N3.frac (9259648147159892753216457267012163502921) (386895728095051713413007314598025000000) := rfl
  have hInt10 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12380663299041654829216234067136800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9259648147159892753216457267012163502921 : Int) * 1 * (12380663299041654829216234067136800000000 : Int) = (9259648147159892753216457267012163502921 : Int) * 386895728095051713413007314598025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK) = N3.frac (9259648147159892753216457267012163502921) (12380663299041654829216234067136800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12380663299041654829216234067136800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822338073576 : Int)-1) * 12380663299041654829216234067136800000000 < (9259648147159892753216457267012163502921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177496492839639438924833098066840733695 rfl
  have hInt18 : (9259648147159892753216457267012163502921 : Int) * 1099511627776 ≤ (822338073576 : Int) * 12380663299041654829216234067136800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10203166806202015390291400969069959266304 rfl
  have hBridge19 : (rup (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK)) = N3.frac (822338073576) 1099511627776 := root129_rup_cert (822338073576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082F02LogUp = N3.frac (102792259197) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822338073576 : Int) * 137438953472 = (102792259197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082F02LogArgument / pow2z q11EdgeS002G029082F02LogK)) = q11EdgeS002G029082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082F02LogY_exact : logCoordinate q11EdgeS002G029082F02LogDown = q11EdgeS002G029082F02LogY := by
  have hBridge1 : q11EdgeS002G029082F02LogDown = N3.frac (822338073575) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822338073575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277173554201 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082F02LogDown - (1 : Rat)) = N3.frac (-277173554201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822338073575 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921849701351 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082F02LogDown + (1 : Rat)) = N3.frac (1921849701351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277173554201 : Int) * 1099511627776 * (1921849701351 : Int) = (-277173554201 : Int) * 1099511627776 * (1921849701351 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082F02LogDown - (1 : Rat)) / (q11EdgeS002G029082F02LogDown + (1 : Rat))) = N3.frac (-277173554201) (1921849701351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082F02LogDown = ((q11EdgeS002G029082F02LogDown - (1 : Rat)) / (q11EdgeS002G029082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082F02LogDown = N3.frac (-277173554201) (1921849701351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt23 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277173554201 : Int) * 1921849701351 = (-277173554201 : Int) * 1921849701351 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082F02LogDown = q11EdgeS002G029082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082F02LogH0 : Rat := ((88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804 : Rat) / 88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795)
def q11EdgeS002G029082F02LogH1 : Rat := ((8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409 : Rat) / 23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795)
def q11EdgeS002G029082F02LogH2 : Rat := ((1312790794361415738815961878947879841982932128683858612623337930296654976544 : Rat) / 6466302213307485170113287503439452376723169072336871476990238887593438768795)
def q11EdgeS002G029082F02LogH3 : Rat := ((50843621626157237896546466707632425834199536905757 : Rat) / 350144374076508773900588291051220466071331035586959)
def q11EdgeS002G029082F02LogH4 : Rat := ((1530370208620294035785660 : Rat) / 13542856340137402267825737)
def q11EdgeS002G029082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F02LogP1 : Rat := ((76825179148414684748401 : Rat) / 3693506274582927891225201)
def q11EdgeS002G029082F02LogP2 : Rat := ((5902108151186010466075872226525252400672056801 : Rat) / 13641988600383458723399543807190407769012897490401)
def q11EdgeS002G029082F02LogP3 : Rat := ((453430516068183836961391922383035779047581087304702498665833865925201 : Rat) / 50386770493305079247636006520307421117323395368858738781742121202026795601)
def q11EdgeS002G029082F02LogP4 : Rat := ((34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601 : Rat) / 186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801)
def q11EdgeS002G029082F02LogP5 : Rat := ((2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001 : Rat) / 687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001)
def q11EdgeS002G029082F02LogP6 : Rat := ((205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401 : Rat) / 2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201)
theorem q11EdgeS002G029082F02LogH6_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 6 0 = q11EdgeS002G029082F02LogH6 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082F02LogH5_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 5 1 = q11EdgeS002G029082F02LogH5 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76825179148414684748401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3693506274582927891225201 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH6)) = q11EdgeS002G029082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 5 0 q11EdgeS002G029082F02LogH6 q11EdgeS002G029082F02LogH5 q11EdgeS002G029082F02LogH6_exact hBridge32
theorem q11EdgeS002G029082F02LogH4_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 4 2 = q11EdgeS002G029082F02LogH4 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH4 = N3.frac (1530370208620294035785660) (13542856340137402267825737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40628569020412206803477211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76825179148414684748401 : Int) * (1 : Int) * (40628569020412206803477211 : Int) = (76825179148414684748401 : Int) * 3693506274582927891225201 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH5) = N3.frac (76825179148414684748401) (40628569020412206803477211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40628569020412206803477211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13542856340137402267825737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40628569020412206803477211 + (76825179148414684748401 : Int) * 9) * (13542856340137402267825737 : Int) = (1530370208620294035785660 : Int) * 9 * 40628569020412206803477211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH5)) = N3.frac (1530370208620294035785660) (13542856340137402267825737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13542856340137402267825737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13542856340137402267825737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1530370208620294035785660 : Int) * 13542856340137402267825737 = (1530370208620294035785660 : Int) * 13542856340137402267825737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH5)) = q11EdgeS002G029082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 4 1 q11EdgeS002G029082F02LogH5 q11EdgeS002G029082F02LogH4 q11EdgeS002G029082F02LogH5_exact hBridge32
theorem q11EdgeS002G029082F02LogH3_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 3 3 = q11EdgeS002G029082F02LogH3 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH3 = N3.frac (50843621626157237896546466707632425834199536905757) (350144374076508773900588291051220466071331035586959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F02LogH4 = N3.frac (1530370208620294035785660) (13542856340137402267825737) := rfl
  have hInt19 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13542856340137402267825737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50020624868072681985798327293031495153047290798137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76825179148414684748401 : Int) * (1530370208620294035785660 : Int) * (50020624868072681985798327293031495153047290798137 : Int) = (117570965440650844392591344942990097307463729660 : Int) * 3693506274582927891225201 * 13542856340137402267825737 := rfl
  have hBridge23 : ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH4) = N3.frac (117570965440650844392591344942990097307463729660) (50020624868072681985798327293031495153047290798137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50020624868072681985798327293031495153047290798137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350144374076508773900588291051220466071331035586959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50020624868072681985798327293031495153047290798137 + (117570965440650844392591344942990097307463729660 : Int) * 7) * (350144374076508773900588291051220466071331035586959 : Int) = (50843621626157237896546466707632425834199536905757 : Int) * 7 * 50020624868072681985798327293031495153047290798137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH4)) = N3.frac (50843621626157237896546466707632425834199536905757) (350144374076508773900588291051220466071331035586959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350144374076508773900588291051220466071331035586959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350144374076508773900588291051220466071331035586959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50843621626157237896546466707632425834199536905757 : Int) * 350144374076508773900588291051220466071331035586959 = (50843621626157237896546466707632425834199536905757 : Int) * 350144374076508773900588291051220466071331035586959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH4)) = q11EdgeS002G029082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 3 2 q11EdgeS002G029082F02LogH4 q11EdgeS002G029082F02LogH3 q11EdgeS002G029082F02LogH4_exact hBridge32
theorem q11EdgeS002G029082F02LogH2_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 2 4 = q11EdgeS002G029082F02LogH2 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH2 = N3.frac (1312790794361415738815961878947879841982932128683858612623337930296654976544) (6466302213307485170113287503439452376723169072336871476990238887593438768795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F02LogH3 = N3.frac (50843621626157237896546466707632425834199536905757) (350144374076508773900588291051220466071331035586959) := rfl
  have hInt19 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350144374076508773900588291051220466071331035586959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1293260442661497034022657500687890475344633814467374295398047777518687753759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76825179148414684748401 : Int) * (50843621626157237896546466707632425834199536905757 : Int) * (1293260442661497034022657500687890475344633814467374295398047777518687753759 : Int) = (3906070339983740958660875651997873327659662843296863445058030555593444557 : Int) * 3693506274582927891225201 * 350144374076508773900588291051220466071331035586959 := rfl
  have hBridge23 : ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH3) = N3.frac (3906070339983740958660875651997873327659662843296863445058030555593444557) (1293260442661497034022657500687890475344633814467374295398047777518687753759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1293260442661497034022657500687890475344633814467374295398047777518687753759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6466302213307485170113287503439452376723169072336871476990238887593438768795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1293260442661497034022657500687890475344633814467374295398047777518687753759 + (3906070339983740958660875651997873327659662843296863445058030555593444557 : Int) * 5) * (6466302213307485170113287503439452376723169072336871476990238887593438768795 : Int) = (1312790794361415738815961878947879841982932128683858612623337930296654976544 : Int) * 5 * 1293260442661497034022657500687890475344633814467374295398047777518687753759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH3)) = N3.frac (1312790794361415738815961878947879841982932128683858612623337930296654976544) (6466302213307485170113287503439452376723169072336871476990238887593438768795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6466302213307485170113287503439452376723169072336871476990238887593438768795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6466302213307485170113287503439452376723169072336871476990238887593438768795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1312790794361415738815961878947879841982932128683858612623337930296654976544 : Int) * 6466302213307485170113287503439452376723169072336871476990238887593438768795 = (1312790794361415738815961878947879841982932128683858612623337930296654976544 : Int) * 6466302213307485170113287503439452376723169072336871476990238887593438768795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH3)) = q11EdgeS002G029082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 2 3 q11EdgeS002G029082F02LogH3 q11EdgeS002G029082F02LogH2 q11EdgeS002G029082F02LogH3_exact hBridge32
theorem q11EdgeS002G029082F02LogH1_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 1 5 = q11EdgeS002G029082F02LogH1 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH1 = N3.frac (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409) (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F02LogH2 = N3.frac (1312790794361415738815961878947879841982932128683858612623337930296654976544) (6466302213307485170113287503439452376723169072336871476990238887593438768795) := rfl
  have hInt19 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6466302213307485170113287503439452376723169072336871476990238887593438768795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76825179148414684748401 : Int) * (1312790794361415738815961878947879841982932128683858612623337930296654976544 : Int) * (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) = (100855387961205386713705961367222617296531001115327499217410196004829621170344406348752053196506144 : Int) * 3693506274582927891225201 * 6466302213307485170113287503439452376723169072336871476990238887593438768795 := rfl
  have hBridge23 : ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH2) = N3.frac (100855387961205386713705961367222617296531001115327499217410196004829621170344406348752053196506144) (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 + (100855387961205386713705961367222617296531001115327499217410196004829621170344406348752053196506144 : Int) * 3) * (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) = (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409 : Int) * 3 * 23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH2)) = N3.frac (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409) (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409 : Int) * 23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 = (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409 : Int) * 23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH2)) = q11EdgeS002G029082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 1 4 q11EdgeS002G029082F02LogH2 q11EdgeS002G029082F02LogH1 q11EdgeS002G029082F02LogH2_exact hBridge32
theorem q11EdgeS002G029082F02LogH0_exact : hsum (q11EdgeS002G029082F02LogY ^ 2) 0 6 = q11EdgeS002G029082F02LogH0 := by
  have hBridge1 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt2 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge6 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge8 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082F02LogH0 = N3.frac (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804) (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082F02LogH1 = N3.frac (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409) (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795) := rfl
  have hInt19 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76825179148414684748401 : Int) * (8061964654028095613448228252762685222564042404135073230770505961992982164370303084510830708368640409 : Int) * (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) = (619361878833895459112606489382336268438050923555425747556511514609434711372737847355961132677917030319076345785164606736009 : Int) * 3693506274582927891225201 * 23883327798200670680203566874186387815802534209059237194659287297964457629599876034486235965516402795 := rfl
  have hBridge23 : ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH1) = N3.frac (619361878833895459112606489382336268438050923555425747556511514609434711372737847355961132677917030319076345785164606736009) (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 + (619361878833895459112606489382336268438050923555425747556511514609434711372737847355961132677917030319076345785164606736009 : Int) * 1) * (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) = (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804 : Int) * 1 * 88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH1)) = N3.frac (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804) (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804 : Int) * 88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 = (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804 : Int) * 88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082F02LogY ^ 2) * q11EdgeS002G029082F02LogH1)) = q11EdgeS002G029082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 0 5 q11EdgeS002G029082F02LogH1 q11EdgeS002G029082F02LogH0 q11EdgeS002G029082F02LogH1_exact hBridge32
theorem q11EdgeS002G029082F02LogP0_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F02LogP0 := by
  have hBridge1 : q11EdgeS002G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082F02LogP1_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F02LogP1 := by
  have hBridge1 : q11EdgeS002G029082F02LogP1 = N3.frac (76825179148414684748401) (3693506274582927891225201) := rfl
  have hBridge2 : q11EdgeS002G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt4 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge8 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge10 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76825179148414684748401 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1 * 3693506274582927891225201 := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogP0 * (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76825179148414684748401 : Int) * 3693506274582927891225201 = (76825179148414684748401 : Int) * 3693506274582927891225201 := rfl
  have hBridge19 : (q11EdgeS002G029082F02LogP0 * (q11EdgeS002G029082F02LogY ^ 2)) = q11EdgeS002G029082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 0 q11EdgeS002G029082F02LogP0 q11EdgeS002G029082F02LogP1 q11EdgeS002G029082F02LogP0_exact hBridge19
theorem q11EdgeS002G029082F02LogP2_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F02LogP2 := by
  have hBridge1 : q11EdgeS002G029082F02LogP2 = N3.frac (5902108151186010466075872226525252400672056801) (13641988600383458723399543807190407769012897490401) := rfl
  have hBridge2 : q11EdgeS002G029082F02LogP1 = N3.frac (76825179148414684748401) (3693506274582927891225201) := rfl
  have hBridge3 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt4 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge8 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge10 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge9.trans hBridge8
  have hInt11 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13641988600383458723399543807190407769012897490401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76825179148414684748401 : Int) * (76825179148414684748401 : Int) * (13641988600383458723399543807190407769012897490401 : Int) = (5902108151186010466075872226525252400672056801 : Int) * 3693506274582927891225201 * 3693506274582927891225201 := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogP1 * (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (5902108151186010466075872226525252400672056801) (13641988600383458723399543807190407769012897490401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13641988600383458723399543807190407769012897490401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13641988600383458723399543807190407769012897490401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5902108151186010466075872226525252400672056801 : Int) * 13641988600383458723399543807190407769012897490401 = (5902108151186010466075872226525252400672056801 : Int) * 13641988600383458723399543807190407769012897490401 := rfl
  have hBridge19 : (q11EdgeS002G029082F02LogP1 * (q11EdgeS002G029082F02LogY ^ 2)) = q11EdgeS002G029082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 1 q11EdgeS002G029082F02LogP1 q11EdgeS002G029082F02LogP2 q11EdgeS002G029082F02LogP1_exact hBridge19
theorem q11EdgeS002G029082F02LogP3_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F02LogP3 := by
  have hBridge1 : q11EdgeS002G029082F02LogP3 = N3.frac (453430516068183836961391922383035779047581087304702498665833865925201) (50386770493305079247636006520307421117323395368858738781742121202026795601) := rfl
  have hBridge2 : q11EdgeS002G029082F02LogP2 = N3.frac (5902108151186010466075872226525252400672056801) (13641988600383458723399543807190407769012897490401) := rfl
  have hBridge3 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt4 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge8 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge10 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge9.trans hBridge8
  have hInt11 : (13641988600383458723399543807190407769012897490401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50386770493305079247636006520307421117323395368858738781742121202026795601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5902108151186010466075872226525252400672056801 : Int) * (76825179148414684748401 : Int) * (50386770493305079247636006520307421117323395368858738781742121202026795601 : Int) = (453430516068183836961391922383035779047581087304702498665833865925201 : Int) * 13641988600383458723399543807190407769012897490401 * 3693506274582927891225201 := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogP2 * (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (453430516068183836961391922383035779047581087304702498665833865925201) (50386770493305079247636006520307421117323395368858738781742121202026795601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50386770493305079247636006520307421117323395368858738781742121202026795601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50386770493305079247636006520307421117323395368858738781742121202026795601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (453430516068183836961391922383035779047581087304702498665833865925201 : Int) * 50386770493305079247636006520307421117323395368858738781742121202026795601 = (453430516068183836961391922383035779047581087304702498665833865925201 : Int) * 50386770493305079247636006520307421117323395368858738781742121202026795601 := rfl
  have hBridge19 : (q11EdgeS002G029082F02LogP2 * (q11EdgeS002G029082F02LogY ^ 2)) = q11EdgeS002G029082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 2 q11EdgeS002G029082F02LogP2 q11EdgeS002G029082F02LogP3 q11EdgeS002G029082F02LogP2_exact hBridge19
theorem q11EdgeS002G029082F02LogP4_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F02LogP4 := by
  have hBridge1 : q11EdgeS002G029082F02LogP4 = N3.frac (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601) (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801) := rfl
  have hBridge2 : q11EdgeS002G029082F02LogP3 = N3.frac (453430516068183836961391922383035779047581087304702498665833865925201) (50386770493305079247636006520307421117323395368858738781742121202026795601) := rfl
  have hBridge3 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt4 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge8 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge10 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge9.trans hBridge8
  have hInt11 : (50386770493305079247636006520307421117323395368858738781742121202026795601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453430516068183836961391922383035779047581087304702498665833865925201 : Int) * (76825179148414684748401 : Int) * (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 : Int) = (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601 : Int) * 50386770493305079247636006520307421117323395368858738781742121202026795601 * 3693506274582927891225201 := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogP3 * (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601) (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601 : Int) * 186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 = (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601 : Int) * 186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 := rfl
  have hBridge19 : (q11EdgeS002G029082F02LogP3 * (q11EdgeS002G029082F02LogY ^ 2)) = q11EdgeS002G029082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 3 q11EdgeS002G029082F02LogP3 q11EdgeS002G029082F02LogP4 q11EdgeS002G029082F02LogP3_exact hBridge19
theorem q11EdgeS002G029082F02LogP5_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F02LogP5 := by
  have hBridge1 : q11EdgeS002G029082F02LogP5 = N3.frac (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001) (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001) := rfl
  have hBridge2 : q11EdgeS002G029082F02LogP4 = N3.frac (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601) (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801) := rfl
  have hBridge3 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt4 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge8 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge10 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge9.trans hBridge8
  have hInt11 : (186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34834880628296346577030028798708184415108324760625325113442514307392376947774805143770353601 : Int) * (76825179148414684748401 : Int) * (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 : Int) = (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001 : Int) * 186103852972992239066521300318335489473785980849812237880461978945177591918960072995996643887140801 * 3693506274582927891225201 := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogP4 * (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001) (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001 : Int) * 687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 = (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001 : Int) * 687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 := rfl
  have hBridge19 : (q11EdgeS002G029082F02LogP4 * (q11EdgeS002G029082F02LogY ^ 2)) = q11EdgeS002G029082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 4 q11EdgeS002G029082F02LogP4 q11EdgeS002G029082F02LogP5 q11EdgeS002G029082F02LogP4_exact hBridge19
theorem q11EdgeS002G029082F02LogP6_exact : (q11EdgeS002G029082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F02LogP6 := by
  have hBridge1 : q11EdgeS002G029082F02LogP6 = N3.frac (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401) (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201) := rfl
  have hBridge2 : q11EdgeS002G029082F02LogP5 = N3.frac (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001) (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001) := rfl
  have hBridge3 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hInt4 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge8 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge10 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge9.trans hBridge8
  have hInt11 : (687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2676195944882507117523152483517918693722732735289203523342485096161069235570882695739922658955983121663553489342001 : Int) * (76825179148414684748401 : Int) * (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 : Int) = (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401 : Int) * 687375748679805514107935545752196223139454077664421584500600293499475915072007425564422558222602398877865943347008686526001 * 3693506274582927891225201 := rfl
  have hBridge15 : (q11EdgeS002G029082F02LogP5 * (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401) (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401 : Int) * 2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 = (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401 : Int) * 2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 := rfl
  have hBridge19 : (q11EdgeS002G029082F02LogP5 * (q11EdgeS002G029082F02LogY ^ 2)) = q11EdgeS002G029082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02LogY ^ 2) 5 q11EdgeS002G029082F02LogP5 q11EdgeS002G029082F02LogP6 q11EdgeS002G029082F02LogP5_exact hBridge19
def q11EdgeS002G029082F02LogPositive : QI := ⟨((1745621004367 : Rat) / 549755813888), ((872810502197 : Rat) / 274877906944)⟩
theorem q11EdgeS002G029082F02LogPositive_exact : logPos q11EdgeS002G029082F02LogArgument q11EdgeS002G029082F02LogK = q11EdgeS002G029082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082F02LogArgument q11EdgeS002G029082F02LogK q11EdgeS002G029082F02LogDown q11EdgeS002G029082F02LogUp q11EdgeS002G029082F02LogY q11EdgeS002G029082F02LogH0 q11EdgeS002G029082F02LogP6 q11EdgeS002G029082F02LogPositive
    q11EdgeS002G029082F02LogDown_exact q11EdgeS002G029082F02LogUp_exact q11EdgeS002G029082F02LogY_exact q11EdgeS002G029082F02LogH0_exact q11EdgeS002G029082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02LogDown = N3.frac (822338073575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082F02LogUp = N3.frac (102792259197) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G029082F02LogY = N3.frac (-277173554201) (1921849701351) := rfl
  have hBridge7 : q11EdgeS002G029082F02LogH0 = N3.frac (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804) (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795) := rfl
  have hBridge8 : q11EdgeS002G029082F02LogP6 = N3.frac (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401) (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822338073575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822338073574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921849701351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921849701350 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277173554201 : Int) * 1 < (0 : Int) * 1921849701351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277173554200 rfl
  have hBridge16 : q11EdgeS002G029082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082F02LogY) = N3.frac (277173554201) (1921849701351) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277173554201) (1921849701351))
  have hInt18 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277173554201 : Int) * (88832582959408936436297668194247518238001324223822862425133549180375510478947024128123522771245224886311872408651279377572804 : Int) * (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) = (-24622042747714561826249915519008178292750396057661540413815720098410310679269466461584100007258796064288597830049101805867669133317549604 : Int) * 1921849701351 * 88213221080575040977185061704865181969563273300267436677577037665766075767574286280767561638567307855992796062866114770836795 := rfl
  have hBridge22 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0) = N3.frac (-24622042747714561826249915519008178292750396057661540413815720098410310679269466461584100007258796064288597830049101805867669133317549604) (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24622042747714561826249915519008178292750396057661540413815720098410310679269466461584100007258796064288597830049101805867669133317549604 : Int) * (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) = (-49244085495429123652499831038016356585500792115323080827631440196820621358538932923168200014517592128577195660098203611735338266635099208 : Int) * 1 * 169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) = N3.frac (-49244085495429123652499831038016356585500792115323080827631440196820621358538932923168200014517592128577195660098203611735338266635099208) (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4879243221297739624898301637934905959934247036226083349314681199080135643776592572336511219699633742786049952194436878102112041963786704836942437169679206772551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277173554201 : Int) * (205599232901859520757176658511521401139267071841598708273406787169143112248620122439636587580242304430627137391120388717094541319726890401 : Int) * (4879243221297739624898301637934905959934247036226083349314681199080135643776592572336511219699633742786049952194436878102112041963786704836942437169679206772551 : Int) = (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * 1921849701351 * 2538826640744999379114718220030901295076560558600212094965488018538474330605100779571378587253051719604908270926808586581975500733245582808232951201 := rfl
  have hBridge32 : ((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) = N3.frac (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601) (4879243221297739624898301637934905959934247036226083349314681199080135643776592572336511219699633742786049952194436878102112041963786704836942437169679206772551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921849701351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277173554201 : Int) * (-277173554201 : Int) * (3693506274582927891225201 : Int) = (76825179148414684748401 : Int) * 1921849701351 * 1921849701351 := rfl
  have hBridge37 : (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) = N3.frac (76825179148414684748401) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082F02LogY ^ 2) = (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogY) := pow_two q11EdgeS002G029082F02LogY
  have hBridge39 : (q11EdgeS002G029082F02LogY ^ 2) = N3.frac (76825179148414684748401) (3693506274582927891225201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3693506274582927891225201 - (76825179148414684748401 : Int) * 1) * (3693506274582927891225201 : Int) = (3616681095434513206476800 : Int) * 1 * 3693506274582927891225201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2)) = N3.frac (3616681095434513206476800) (3693506274582927891225201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4879243221297739624898301637934905959934247036226083349314681199080135643776592572336511219699633742786049952194436878102112041963786704836942437169679206772551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3693506274582927891225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4777754633836976515008440255164474935017730835458711713725760538328059129457586937796143999793792750347545988285238392807350567765170403805974898632186186956800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3616681095434513206476800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * 3693506274582927891225201 * (4777754633836976515008440255164474935017730835458711713725760538328059129457586937796143999793792750347545988285238392807350567765170403805974898632186186956800 : Int) = (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * 4879243221297739624898301637934905959934247036226083349314681199080135643776592572336511219699633742786049952194436878102112041963786704836942437169679206772551 * (3616681095434513206476800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))) = N3.frac (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601) (4777754633836976515008440255164474935017730835458711713725760538328059129457586937796143999793792750347545988285238392807350567765170403805974898632186186956800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4777754633836976515008440255164474935017730835458711713725760538328059129457586937796143999793792750347545988285238392807350567765170403805974898632186186956800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * (2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 : Int) = (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * 1 * 4777754633836976515008440255164474935017730835458711713725760538328059129457586937796143999793792750347545988285238392807350567765170403805974898632186186956800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2)))) = N3.frac (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601) (2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G029082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G029082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G029082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((102792259197 : Int) * 1099511627776 - (822338073575 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G029082F02LogUp - q11EdgeS002G029082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822338073575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822338073575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822338073575 : Int) = (1 : Int) * 1099511627776 * (822338073575 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082F02LogUp - q11EdgeS002G029082F02LogDown) / q11EdgeS002G029082F02LogDown) = N3.frac (1) (822338073575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49244085495429123652499831038016356585500792115323080827631440196820621358538932923168200014517592128577195660098203611735338266635099208 : Int) * 2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 - (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * 169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045) * (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) = (-53430045926371801374094406414289359808018447980850372285456722268244984883830811124057917504585292984398903800324893628184061422244909169635365310543391374706597 : Int) * 169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 * 2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) = N3.frac (-53430045926371801374094406414289359808018447980850372285456722268244984883830811124057917504585292984398903800324893628184061422244909169635365310543391374706597) (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53430045926371801374094406414289359808018447980850372285456722268244984883830811124057917504585292984398903800324893628184061422244909169635365310543391374706597 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800) * (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 : Int) = (2228049206504845321999516969633317279149268702389632335260536214996516329684322936471034612930868085959094382444054682462328574279421943769663787411777848306282553570845284387 : Int) * 183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogK : Rat) * L2.lo)) = N3.frac (2228049206504845321999516969633317279149268702389632335260536214996516329684322936471034612930868085959094382444054682462328574279421943769663787411777848306282553570845284387) (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49244085495429123652499831038016356585500792115323080827631440196820621358538932923168200014517592128577195660098203611735338266635099208 : Int) * 2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 + (56986670124407582390277189117675245061646104886501920454110703250347759777568736494481868058414973803815573310099180798193792703724555327078760124601 : Int) * 169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045) * (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) = (-53430045917595854174935638726186672683896460241356872132935426518311936583277256118312332084435085303402997834537295338428787579323065093261783790173262315518043 : Int) * 169532552588912880009347698042153656871923446764016965327231733516247810870539880178400114870129064806551831229026691293430384275112010045 * 2388877316918488257504220127582237467508865417729355856862880269164029564728793468898071999896896375173772994142619196403675283882585201902987449316093093478400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) = N3.frac (-53430045917595854174935638726186672683896460241356872132935426518311936583277256118312332084435085303402997834537295338428787579323065093261783790173262315518043) (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822338073575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53430045917595854174935638726186672683896460241356872132935426518311936583277256118312332084435085303402997834537295338428787579323065093261783790173262315518043 : Int) * 822338073575 + (1 : Int) * 183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800) * (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) = (-53430045917372170559505971617783476614812115966718520712171148790362227404295161854303455414924433254311460645475702860223578657718035786858665070210096059906139 : Int) * 183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 * 822338073575 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogUp - q11EdgeS002G029082F02LogDown) / q11EdgeS002G029082F02LogDown)) = N3.frac (-53430045917372170559505971617783476614812115966718520712171148790362227404295161854303455414924433254311460645475702860223578657718035786858665070210096059906139) (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53430045917372170559505971617783476614812115966718520712171148790362227404295161854303455414924433254311460645475702860223578657718035786858665070210096059906139 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800) * (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 : Int) = (2228049206539176189063070408062270454397778898172297637530572861510297150471477546812612575699733462300392298378844324309566677639681121066844402740101558242550818982171486173 : Int) * 183943553402723595827824949823832284998182637165160400978441780725630276484117097105151543992061020888380520548981678123082996858959060546530033597339168197836800 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogUp - q11EdgeS002G029082F02LogDown) / q11EdgeS002G029082F02LogDown)) + ((q11EdgeS002G029082F02LogK : Rat) * L2.hi)) = N3.frac (2228049206539176189063070408062270454397778898172297637530572861510297150471477546812612575699733462300392298378844324309566677639681121066844402740101558242550818982171486173) (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491242008734 : Int) * 701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 ≤ (2228049206504845321999516969633317279149268702389632335260536214996516329684322936471034612930868085959094382444054682462328574279421943769663787411777848306282553570845284387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75974479343249486926734978408658691292327975320887532844441820968744054778323665526386716631704195215008328527771991557904028353328211256095242173792799270019972604008333312 rfl
  have hInt115 : (2228049206504845321999516969633317279149268702389632335260536214996516329684322936471034612930868085959094382444054682462328574279421943769663787411777848306282553570845284387 : Int) * 1099511627776 < ((3491242008734 : Int)+1) * 701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625714490851466378505336515975467151748835038767401350282548614538573589280350563542947481336057877876042851544942539856444561959473380794571695071916307929980027395991666687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogK : Rat) * L2.lo))) = N3.frac (3491242008734) 1099511627776 := root129_rdn_cert (3491242008734 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491242008788 : Int)-1) * 701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 < (2228049206539176189063070408062270454397778898172297637530572861510297150471477546812612575699733462300392298378844324309566677639681121066844402740101558242550818982171486173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633646587032414948807043621223227694041465051364637846653414618854612167719978741256768217967625203406263560274716382086932121040486287689246557632795839089290285248306741247 rfl
  have hInt119 : (2228049206539176189063070408062270454397778898172297637530572861510297150471477546812612575699733462300392298378844324309566677639681121066844402740101558242550818982171486173 : Int) * 1099511627776 ≤ (3491242008788 : Int) * 701688970194715865432071494384125843041163014088288883126990435507317644058674229069334197967762073091051180072714531414348590312801592050666937245709107200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68042383162300916625027873160898148999697962723651036473575816652705476338695487812565980000136869684787619797998149327416469272315304361420379612913268110709714751693258752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogUp - q11EdgeS002G029082F02LogDown) / q11EdgeS002G029082F02LogDown)) + ((q11EdgeS002G029082F02LogK : Rat) * L2.hi))) = N3.frac (3491242008788) 1099511627776 := root129_rup_cert (3491242008788 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082F02LogPositive.lo = N3.frac (1745621004367) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G029082F02LogPositive.hi = N3.frac (872810502197) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491242008734 : Int) * 549755813888 = (1745621004367 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogK : Rat) * L2.lo))) = q11EdgeS002G029082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491242008788 : Int) * 274877906944 = (872810502197 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082F02LogY * q11EdgeS002G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082F02LogY) * q11EdgeS002G029082F02LogP6) / ((1 : Rat) - (q11EdgeS002G029082F02LogY ^ 2))))) + ((q11EdgeS002G029082F02LogUp - q11EdgeS002G029082F02LogDown) / q11EdgeS002G029082F02LogDown)) + ((q11EdgeS002G029082F02LogK : Rat) * L2.hi))) = q11EdgeS002G029082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082F02LogValue : QI := ⟨((1745621004367 : Rat) / 549755813888), ((872810502197 : Rat) / 274877906944)⟩
theorem q11EdgeS002G029082F02LogValue_exact : logI q11EdgeS002G029082F02LogArgument = q11EdgeS002G029082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082F02LogArgument q11EdgeS002G029082F02LogK q11EdgeS002G029082F02LogPositive q11EdgeS002G029082F02LogValue q11EdgeS002G029082F02LogK_exact q11EdgeS002G029082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02LogArgument = N3.frac (9259648147159892753216457267012163502921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (9259648147159892753216457267012163502921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9259648147159892753216457267012163502920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F02LogPositive.lo = N3.frac (1745621004367) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G029082F02LogPositive.hi = N3.frac (872810502197) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G029082F02LogValue.lo = N3.frac (1745621004367) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G029082F02LogValue.hi = N3.frac (872810502197) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745621004367 : Int) * 549755813888 = (1745621004367 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G029082F02LogPositive.lo = q11EdgeS002G029082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (872810502197 : Int) * 274877906944 = (872810502197 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G029082F02LogPositive.hi = q11EdgeS002G029082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082F02AtanMagnitude : Rat := ((96153372978122053661 : Rat) / 3765237321875000000)
def q11EdgeS002G029082F02AtanReduced : Rat := ((3765237321875000000 : Rat) / 96153372978122053661)
def q11EdgeS002G029082F02AtanRatio : Rat := ((3765237321875000000 : Rat) / 96153372978122053661)
def q11EdgeS002G029082F02AtanDown : Rat := ((21527701465 : Rat) / 549755813888)
def q11EdgeS002G029082F02AtanUp : Rat := ((43055402931 : Rat) / 1099511627776)
def q11EdgeS002G029082F02AtanIndex : Nat := 0
theorem q11EdgeS002G029082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082F02AtanArgument = q11EdgeS002G029082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082F02AtanArgument = N3.frac (96153372978122053661) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (96153372978122053661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96153372978122053661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082F02AtanMagnitude = N3.frac (96153372978122053661) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (96153372978122053661 : Int) * 3765237321875000000 = (96153372978122053661 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082F02AtanArgument = q11EdgeS002G029082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082F02AtanMagnitude = q11EdgeS002G029082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G029082F02AtanMagnitude = N3.frac (96153372978122053661) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (96153372978122053661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92388135656247053660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (96153372978122053661 : Int) = (3765237321875000000 : Int) * 1 * (96153372978122053661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082F02AtanMagnitude) = N3.frac (3765237321875000000) (96153372978122053661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082F02AtanReduced = N3.frac (3765237321875000000) (96153372978122053661) := rfl
  have hInt14 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 96153372978122053661 = (3765237321875000000 : Int) * 96153372978122053661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082F02AtanMagnitude) = q11EdgeS002G029082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082F02AtanIndex_exact : atIdx q11EdgeS002G029082F02AtanReduced = q11EdgeS002G029082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G029082F02AtanReduced = N3.frac (3765237321875000000) (96153372978122053661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (96153372978122053661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96153372978122053660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3765237321875000000 : Int) * 8 < (1 : Int) * 96153372978122053661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66031474403122053660 rfl
  have hBridge13 : q11EdgeS002G029082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G029082F02AtanIndex]
theorem q11EdgeS002G029082F02AtanRatio_exact : (q11EdgeS002G029082F02AtanReduced - (q11EdgeS002G029082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082F02AtanReduced * ((q11EdgeS002G029082F02AtanIndex : Rat) / 4)) = q11EdgeS002G029082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G029082F02AtanReduced = N3.frac (3765237321875000000) (96153372978122053661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G029082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G029082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G029082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 1 - (0 : Int) * 96153372978122053661) * (96153372978122053661 : Int) = (3765237321875000000 : Int) * 96153372978122053661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G029082F02AtanReduced - ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3765237321875000000) (96153372978122053661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 96153372978122053661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G029082F02AtanReduced * ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082F02AtanReduced * ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3765237321875000000 : Int) * 1 * (96153372978122053661 : Int) = (3765237321875000000 : Int) * 96153372978122053661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F02AtanReduced - ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F02AtanReduced * ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3765237321875000000) (96153372978122053661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082F02AtanRatio = N3.frac (3765237321875000000) (96153372978122053661) := rfl
  have hInt35 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (96153372978122053661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3765237321875000000 : Int) * 96153372978122053661 = (3765237321875000000 : Int) * 96153372978122053661 := rfl
  have hBridge38 : ((q11EdgeS002G029082F02AtanReduced - ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082F02AtanReduced * ((q11EdgeS002G029082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082F02AtanDown_exact : rdn q11EdgeS002G029082F02AtanRatio = q11EdgeS002G029082F02AtanDown := by
  have hBridge1 : q11EdgeS002G029082F02AtanRatio = N3.frac (3765237321875000000) (96153372978122053661) := rfl
  have hInt2 : 0 < (96153372978122053661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43055402930 : Int) * 96153372978122053661 ≤ (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86109007306563373270 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 < ((43055402930 : Int)+1) * 96153372978122053661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10044365671558680390 rfl
  have hBridge5 : (rdn q11EdgeS002G029082F02AtanRatio) = N3.frac (43055402930) 1099511627776 := root129_rdn_cert (43055402930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43055402930 : Int) * 549755813888 = (21527701465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082F02AtanRatio) = q11EdgeS002G029082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082F02AtanUp_exact : rup q11EdgeS002G029082F02AtanRatio = q11EdgeS002G029082F02AtanUp := by
  have hBridge1 : q11EdgeS002G029082F02AtanRatio = N3.frac (3765237321875000000) (96153372978122053661) := rfl
  have hInt2 : 0 < (96153372978122053661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43055402931 : Int)-1) * 96153372978122053661 < (3765237321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86109007306563373269 rfl
  have hInt4 : (3765237321875000000 : Int) * 1099511627776 ≤ (43055402931 : Int) * 96153372978122053661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10044365671558680391 rfl
  have hBridge5 : (rup q11EdgeS002G029082F02AtanRatio) = N3.frac (43055402931) 1099511627776 := root129_rup_cert (43055402931 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082F02AtanUp = N3.frac (43055402931) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43055402931 : Int) * 1099511627776 = (43055402931 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082F02AtanRatio) = q11EdgeS002G029082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082F02AtanH0 : Rat := ((1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G029082F02AtanH1 : Rat := ((1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G029082F02AtanH2 : Rat := ((19110711210605417366147475713518666192548237876920349497932360368165159637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G029082F02AtanH3 : Rat := ((9032269773901999342978271017486194552300785126239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G029082F02AtanH4 : Rat := ((3320375026566934762125959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G029082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082F02AtanP1 : Rat := ((463441930366163146225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G029082F02AtanP2 : Rat := ((214778422821515610496847878153390731750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G029082F02AtanP3 : Rat := ((99537326873403183095356937130289691276482922195813852110140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G029082F02AtanP4 : Rat := ((46129770909697737616647144777675746273283805177948732686359229434492196477187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G029082F02AtanP5 : Rat := ((21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G029082F02AtanP6 : Rat := ((9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G029082F02AtanH6_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 6 0 = q11EdgeS002G029082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082F02AtanH5_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 5 1 = q11EdgeS002G029082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-463441930366163146225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH6)) = q11EdgeS002G029082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F02AtanDown ^ 2) 5 0 q11EdgeS002G029082F02AtanH6 q11EdgeS002G029082F02AtanH5 q11EdgeS002G029082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_50788127873d8fe1 : q11EdgeS002G029082F02AtanH4 = N3.frac (3320375026566934762125959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanH4_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 4 2 = q11EdgeS002G029082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH4 = N3.frac (3320375026566934762125959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50788127873d8fe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-463441930366163146225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-463441930366163146225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH5) = N3.frac (-463441930366163146225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-463441930366163146225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320375026566934762125959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH5)) = N3.frac (3320375026566934762125959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320375026566934762125959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320375026566934762125959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH5)) = q11EdgeS002G029082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F02AtanDown ^ 2) 4 1 q11EdgeS002G029082F02AtanH5 q11EdgeS002G029082F02AtanH4 q11EdgeS002G029082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2cad69a4f4b1e0ac : q11EdgeS002G029082F02AtanH3 = N3.frac (9032269773901999342978271017486194552300785126239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanH3_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 3 3 = q11EdgeS002G029082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH3 = N3.frac (9032269773901999342978271017486194552300785126239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2cad69a4f4b1e0ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F02AtanH4 = N3.frac (3320375026566934762125959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50788127873d8fe1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-463441930366163146225 : Int) * (3320375026566934762125959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1538801011851780486718412135115233117185354775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH4) = N3.frac (-1538801011851780486718412135115233117185354775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1538801011851780486718412135115233117185354775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032269773901999342978271017486194552300785126239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH4)) = N3.frac (9032269773901999342978271017486194552300785126239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032269773901999342978271017486194552300785126239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032269773901999342978271017486194552300785126239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH4)) = q11EdgeS002G029082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F02AtanDown ^ 2) 3 2 q11EdgeS002G029082F02AtanH4 q11EdgeS002G029082F02AtanH3 q11EdgeS002G029082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93f0be16c7188518 : q11EdgeS002G029082F02AtanH2 = N3.frac (19110711210605417366147475713518666192548237876920349497932360368165159637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanH2_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 2 4 = q11EdgeS002G029082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH2 = N3.frac (19110711210605417366147475713518666192548237876920349497932360368165159637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93f0be16c7188518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F02AtanH3 = N3.frac (9032269773901999342978271017486194552300785126239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2cad69a4f4b1e0ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-463441930366163146225 : Int) * (9032269773901999342978271017486194552300785126239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4185932539605090524333507342649672329247238787192406595631356041297775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH3) = N3.frac (-4185932539605090524333507342649672329247238787192406595631356041297775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4185932539605090524333507342649672329247238787192406595631356041297775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110711210605417366147475713518666192548237876920349497932360368165159637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH3)) = N3.frac (19110711210605417366147475713518666192548237876920349497932360368165159637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110711210605417366147475713518666192548237876920349497932360368165159637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110711210605417366147475713518666192548237876920349497932360368165159637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH3)) = q11EdgeS002G029082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F02AtanDown ^ 2) 2 3 q11EdgeS002G029082F02AtanH3 q11EdgeS002G029082F02AtanH2 q11EdgeS002G029082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ceffc05fe10f5e8c : q11EdgeS002G029082F02AtanH1 = N3.frac (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanH1_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 1 5 = q11EdgeS002G029082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH1 = N3.frac (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ceffc05fe10f5e8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F02AtanH2 = N3.frac (19110711210605417366147475713518666192548237876920349497932360368165159637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93f0be16c7188518
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-463441930366163146225 : Int) * (19110711210605417366147475713518666192548237876920349497932360368165159637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1771340978822649847219112203823806053180815711621614731737834716873496869115446718622659784065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH2) = N3.frac (-1771340978822649847219112203823806053180815711621614731737834716873496869115446718622659784065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1771340978822649847219112203823806053180815711621614731737834716873496869115446718622659784065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH2)) = N3.frac (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH2)) = q11EdgeS002G029082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F02AtanDown ^ 2) 1 4 q11EdgeS002G029082F02AtanH2 q11EdgeS002G029082F02AtanH1 q11EdgeS002G029082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_255735b07ee76fc7 : q11EdgeS002G029082F02AtanH0 = N3.frac (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanH0_exact : hsum (-q11EdgeS002G029082F02AtanDown ^ 2) 0 6 = q11EdgeS002G029082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge8 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (-463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082F02AtanH0 = N3.frac (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_255735b07ee76fc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082F02AtanH1 = N3.frac (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ceffc05fe10f5e8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-463441930366163146225 : Int) * (1925623210965436057313913755472607984857853343133639283150162991091457583815759424591159535850111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-892414538047711103064141793164895589808089780540414776828375876958515219096317067759331547878274242522017323775480975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH1) = N3.frac (-892414538047711103064141793164895589808089780540414776828375876958515219096317067759331547878274242522017323775480975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-892414538047711103064141793164895589808089780540414776828375876958515219096317067759331547878274242522017323775480975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH1)) = N3.frac (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082F02AtanDown ^ 2)) * q11EdgeS002G029082F02AtanH1)) = q11EdgeS002G029082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082F02AtanDown ^ 2) 0 5 q11EdgeS002G029082F02AtanH1 q11EdgeS002G029082F02AtanH0 q11EdgeS002G029082F02AtanH1_exact hBridge33
theorem q11EdgeS002G029082F02AtanP0_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20e96ee2838a29fa : q11EdgeS002G029082F02AtanP1 = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanP1_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP1 = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_20e96ee2838a29fa
  have hBridge2 : q11EdgeS002G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge10 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (463441930366163146225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02AtanP0 * (q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463441930366163146225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (463441930366163146225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F02AtanP0 * (q11EdgeS002G029082F02AtanDown ^ 2)) = q11EdgeS002G029082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02AtanDown ^ 2) 0 q11EdgeS002G029082F02AtanP0 q11EdgeS002G029082F02AtanP1 q11EdgeS002G029082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_747f962acefdd5f0 : q11EdgeS002G029082F02AtanP2 = N3.frac (214778422821515610496847878153390731750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanP2_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP2 = N3.frac (214778422821515610496847878153390731750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_747f962acefdd5f0
  have hBridge2 : q11EdgeS002G029082F02AtanP1 = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_20e96ee2838a29fa
  have hBridge3 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge10 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463441930366163146225 : Int) * (463441930366163146225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (214778422821515610496847878153390731750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02AtanP1 * (q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (214778422821515610496847878153390731750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214778422821515610496847878153390731750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (214778422821515610496847878153390731750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F02AtanP1 * (q11EdgeS002G029082F02AtanDown ^ 2)) = q11EdgeS002G029082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02AtanDown ^ 2) 1 q11EdgeS002G029082F02AtanP1 q11EdgeS002G029082F02AtanP2 q11EdgeS002G029082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe6357bbdd3c4f44 : q11EdgeS002G029082F02AtanP3 = N3.frac (99537326873403183095356937130289691276482922195813852110140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanP3_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP3 = N3.frac (99537326873403183095356937130289691276482922195813852110140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe6357bbdd3c4f44
  have hBridge2 : q11EdgeS002G029082F02AtanP2 = N3.frac (214778422821515610496847878153390731750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_747f962acefdd5f0
  have hBridge3 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge10 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214778422821515610496847878153390731750625 : Int) * (463441930366163146225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (99537326873403183095356937130289691276482922195813852110140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02AtanP2 * (q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (99537326873403183095356937130289691276482922195813852110140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99537326873403183095356937130289691276482922195813852110140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (99537326873403183095356937130289691276482922195813852110140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F02AtanP2 * (q11EdgeS002G029082F02AtanDown ^ 2)) = q11EdgeS002G029082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02AtanDown ^ 2) 2 q11EdgeS002G029082F02AtanP2 q11EdgeS002G029082F02AtanP3 q11EdgeS002G029082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_399e894c0726243e : q11EdgeS002G029082F02AtanP4 = N3.frac (46129770909697737616647144777675746273283805177948732686359229434492196477187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanP4_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP4 = N3.frac (46129770909697737616647144777675746273283805177948732686359229434492196477187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_399e894c0726243e
  have hBridge2 : q11EdgeS002G029082F02AtanP3 = N3.frac (99537326873403183095356937130289691276482922195813852110140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe6357bbdd3c4f44
  have hBridge3 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge10 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99537326873403183095356937130289691276482922195813852110140625 : Int) * (463441930366163146225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (46129770909697737616647144777675746273283805177948732686359229434492196477187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02AtanP3 * (q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (46129770909697737616647144777675746273283805177948732686359229434492196477187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46129770909697737616647144777675746273283805177948732686359229434492196477187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (46129770909697737616647144777675746273283805177948732686359229434492196477187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F02AtanP3 * (q11EdgeS002G029082F02AtanDown ^ 2)) = q11EdgeS002G029082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02AtanDown ^ 2) 3 q11EdgeS002G029082F02AtanP3 q11EdgeS002G029082F02AtanP4 q11EdgeS002G029082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba69f742609217c8 : q11EdgeS002G029082F02AtanP5 = N3.frac (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanP5_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP5 = N3.frac (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba69f742609217c8
  have hBridge2 : q11EdgeS002G029082F02AtanP4 = N3.frac (46129770909697737616647144777675746273283805177948732686359229434492196477187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_399e894c0726243e
  have hBridge3 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge10 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46129770909697737616647144777675746273283805177948732686359229434492196477187890625 : Int) * (463441930366163146225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02AtanP4 * (q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F02AtanP4 * (q11EdgeS002G029082F02AtanDown ^ 2)) = q11EdgeS002G029082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02AtanDown ^ 2) 4 q11EdgeS002G029082F02AtanP4 q11EdgeS002G029082F02AtanP5 q11EdgeS002G029082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b9c8309e4d0b59b : q11EdgeS002G029082F02AtanP6 = N3.frac (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanP6_exact : (q11EdgeS002G029082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G029082F02AtanP6 = N3.frac (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6b9c8309e4d0b59b
  have hBridge2 : q11EdgeS002G029082F02AtanP5 = N3.frac (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba69f742609217c8
  have hBridge3 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21527701465 : Int) * (21527701465 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (463441930366163146225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082F02AtanDown ^ 2) = (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanDown) := pow_two q11EdgeS002G029082F02AtanDown
  have hBridge10 : (q11EdgeS002G029082F02AtanDown ^ 2) = N3.frac (463441930366163146225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21378470077739197288625956874231520234537783507712970883518059914622663695627447201176885721721181640625 : Int) * (463441930366163146225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082F02AtanP5 * (q11EdgeS002G029082F02AtanDown ^ 2)) = N3.frac (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082F02AtanP5 * (q11EdgeS002G029082F02AtanDown ^ 2)) = q11EdgeS002G029082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082F02AtanDown ^ 2) 5 q11EdgeS002G029082F02AtanP5 q11EdgeS002G029082F02AtanP6 q11EdgeS002G029082F02AtanP5_exact hBridge19
def q11EdgeS002G029082F02AtanSeries : QI := ⟨((147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Rat) / (9009 * 2 ^ 507)), ((147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G029082F02AtanShifted : QI := ⟨((147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Rat) / (9009 * 2 ^ 507)), ((147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G029082F02AtanPositive : QI := ⟨((551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G029082F02AtanValue : QI := ⟨((421018852521 : Rat) / 274877906944), ((842037705043 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4bcc09db0d93db7c : q11EdgeS002G029082F02AtanSeries.lo = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45f64b8c30ad32c5 : q11EdgeS002G029082F02AtanSeries.hi = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanSeries_exact : atser q11EdgeS002G029082F02AtanRatio = q11EdgeS002G029082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082F02AtanRatio q11EdgeS002G029082F02AtanDown q11EdgeS002G029082F02AtanUp q11EdgeS002G029082F02AtanH0 q11EdgeS002G029082F02AtanP6 q11EdgeS002G029082F02AtanSeries
    q11EdgeS002G029082F02AtanDown_exact q11EdgeS002G029082F02AtanUp_exact q11EdgeS002G029082F02AtanH0_exact q11EdgeS002G029082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02AtanDown = N3.frac (21527701465) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G029082F02AtanUp = N3.frac (43055402931) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082F02AtanH0 = N3.frac (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_255735b07ee76fc7
  have hBridge7 : q11EdgeS002G029082F02AtanP6 = N3.frac (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6b9c8309e4d0b59b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21527701465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21527701465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G029082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (21527701465 : Int) * (1746665364284440230919935844728404663893088506343143075840014333188147736790347967969686205388777504258533547302312422257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (37601690521570902635880041182265689610004074041377942986465682666195486153938008347920786799338276372985476385011637930509717506505 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanH0) = N3.frac (37601690521570902635880041182265689610004074041377942986465682666195486153938008347920786799338276372985476385011637930509717506505) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21527701465 : Int) * (9907679441102711493233585316099892780598023124879773830113512849639153299788806114367546032911906340024524098005957275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) = N3.frac (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) / (13 : Rat)) = N3.frac (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((37601690521570902635880041182265689610004074041377942986465682666195486153938008347920786799338276372985476385011637930509717506505 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanH0) - ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) / (13 : Rat))) = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((37601690521570902635880041182265689610004074041377942986465682666195486153938008347920786799338276372985476385011637930509717506505 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (213289565218977223428356992196606149899222986001578185031403331689473125213223065578871178281172584332088735560570650016154166259765625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (147737377231228644255371950350510351567712581154889573943712518837085717237569453741203051972511131889280399019576679740152703559662859423068035869934521485 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanH0) + ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) / (13 : Rat))) = N3.frac (147737377231228644255371950350510351567712581154889573943712518837085717237569453741203051972511131889280399019576679740152703559662859423068035869934521485) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43055402931 : Int) * 549755813888 - (21527701465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G029082F02AtanUp - q11EdgeS002G029082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((147737377231228644255371950350510351567712581154889573943712518837085717237569453741203051972511131889280399019576679740152703559662859423068035869934521485 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanH0) + ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F02AtanUp - q11EdgeS002G029082F02AtanDown)) = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G029082F02AtanSeries.lo = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bcc09db0d93db7c
  have hBridge52 : q11EdgeS002G029082F02AtanSeries.hi = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45f64b8c30ad32c5
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanH0) - ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) / (13 : Rat))) = q11EdgeS002G029082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanH0) + ((q11EdgeS002G029082F02AtanDown * q11EdgeS002G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G029082F02AtanUp - q11EdgeS002G029082F02AtanDown)) = q11EdgeS002G029082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6418fd398d9b141 : q11EdgeS002G029082F02AtanShifted.lo = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e33c43edc17fcb3f : q11EdgeS002G029082F02AtanShifted.hi = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanShifted_exact : atanS q11EdgeS002G029082F02AtanReduced = q11EdgeS002G029082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082F02AtanReduced q11EdgeS002G029082F02AtanRatio q11EdgeS002G029082F02AtanIndex q11EdgeS002G029082F02AtanSeries q11EdgeS002G029082F02AtanShifted
    q11EdgeS002G029082F02AtanIndex_exact q11EdgeS002G029082F02AtanRatio_exact q11EdgeS002G029082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02AtanSeries.lo = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bcc09db0d93db7c
  have hBridge5 : q11EdgeS002G029082F02AtanSeries.hi = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45f64b8c30ad32c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G029082F02AtanSeries.lo) = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G029082F02AtanSeries.hi) = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G029082F02AtanShifted.lo = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6418fd398d9b141
  have hBridge17 : q11EdgeS002G029082F02AtanShifted.hi = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e33c43edc17fcb3f
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G029082F02AtanSeries.lo) = q11EdgeS002G029082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G029082F02AtanSeries.hi) = q11EdgeS002G029082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G029082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a8e6fd843e3ad762 : q11EdgeS002G029082F02AtanPositive.lo = N3.frac (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e90dda02276b53d4 : q11EdgeS002G029082F02AtanPositive.hi = N3.frac (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082F02AtanPositive_exact : atanP q11EdgeS002G029082F02AtanMagnitude = q11EdgeS002G029082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082F02AtanMagnitude q11EdgeS002G029082F02AtanReduced q11EdgeS002G029082F02AtanShifted q11EdgeS002G029082F02AtanPositive
    q11EdgeS002G029082F02AtanReduced_exact q11EdgeS002G029082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02AtanMagnitude = N3.frac (96153372978122053661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (96153372978122053661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92388135656247053660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082F02AtanShifted.lo = N3.frac (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6418fd398d9b141
  have hBridge24 : q11EdgeS002G029082F02AtanShifted.hi = N3.frac (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e33c43edc17fcb3f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (147737377234661729300513158115710157407947766121746156056416220631286174396903557012080404080868533950132327628973515778052209451467680078938971924905757837 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F02AtanShifted.hi) = N3.frac (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (147737377231228643959752612957007919896009789970393450183389460238898352784044436019593300426983962996964945921871477855877716072711938500678361433899365235 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F02AtanShifted.lo) = N3.frac (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082F02AtanPositive.lo = N3.frac (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8e6fd843e3ad762
  have hBridge46 : q11EdgeS002G029082F02AtanPositive.hi = N3.frac (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e90dda02276b53d4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082F02AtanShifted.hi) = q11EdgeS002G029082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082F02AtanShifted.lo) = q11EdgeS002G029082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082F02AtanValue_exact : atanI q11EdgeS002G029082F02AtanArgument = q11EdgeS002G029082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082F02AtanArgument q11EdgeS002G029082F02AtanMagnitude q11EdgeS002G029082F02AtanPositive q11EdgeS002G029082F02AtanValue
    q11EdgeS002G029082F02AtanMagnitude_exact q11EdgeS002G029082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02AtanArgument = N3.frac (96153372978122053661) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (96153372978122053661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96153372978122053661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082F02AtanPositive.lo = N3.frac (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8e6fd843e3ad762
  have hBridge10 : q11EdgeS002G029082F02AtanPositive.hi = N3.frac (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e90dda02276b53d4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684075410084 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188572332894045447293190799506440388998210541046945964731937357058285733745140880032318908865019475002049237487608270139242042375910707191505936264162385742201263275114496 rfl
  have hInt13 : (551373873257753895261055642186911759144400313782198623920713048457804090220869070630619308331518423846288389189384162558647772760984777102020224924241987978337491936819971 : Int) * 1099511627776 < ((1684075410084 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171412725535353260067024361366604542182450203494093716523616499572305933391208156404978213470967714350640437040042958861271120029141557286245976639312814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G029082F02AtanPositive.lo) = N3.frac (1684075410084) 1099511627776 := root129_rdn_cert (1684075410084 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684075410086 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188572365871018467809844592277885203471207975677568077804941973843741713712289436947932041662184803426991625333455997069374161689284057011968248075601727210190240871350271 rfl
  have hInt17 : (551373873258081299794406980553428396608960367109542889282585853713291635506424939068481806429113904509085472574339668223025823544774513118606787555859381163557367223993597 : Int) * 1099511627776 ≤ (1684075410086 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171412692558380239550370568595159727709452768863471603450611882786849953424059599489365080673802385925698049194195231931139000715768207465783664827873472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G029082F02AtanPositive.hi) = N3.frac (1684075410086) 1099511627776 := root129_rup_cert (1684075410086 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082F02AtanValue.lo = N3.frac (421018852521) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G029082F02AtanValue.hi = N3.frac (842037705043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684075410084 : Int) * 274877906944 = (421018852521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082F02AtanPositive.lo) = q11EdgeS002G029082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684075410086 : Int) * 549755813888 = (842037705043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082F02AtanPositive.hi) = q11EdgeS002G029082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082F02 : EV := ⟨⟨((1740409377839 : Rat) / 549755813888), ((3480818755811 : Rat) / 1099511627776)⟩, ⟨((1745621004367 : Rat) / 1099511627776), ((872810502197 : Rat) / 549755813888)⟩, ⟨((421018852521 : Rat) / 274877906944), ((842037705043 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G029082F02AtU_exact : edge q11EdgeS002G029082F02U q11EdgeS002G029082Y = q11EdgeS002G029082F02 := by
  refine q11Edge082_exact q11EdgeS002G029082F02U q11EdgeS002G029082Y q11EdgeS002G029082F02LogArgument q11EdgeS002G029082F02AtanArgument q11EdgeS002G029082F02LogValue q11EdgeS002G029082F02AtanValue q11EdgeS002G029082F02
    q11EdgeS002G029082F02LogArgument_exact q11EdgeS002G029082F02AtanArgument_exact q11EdgeS002G029082F02LogValue_exact q11EdgeS002G029082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082F02U = N3.frac (96153372978122053661) (19669665174960445000) := rfl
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
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (96153372978122053661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96153372978122053661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082F02LogValue.lo = N3.frac (1745621004367) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G029082F02LogValue.hi = N3.frac (872810502197) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745621004367 : Int) * (1099511627776 : Int) = (1745621004367 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) = N3.frac (1745621004367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (872810502197 : Int) * (549755813888 : Int) = (872810502197 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) = N3.frac (872810502197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082F02AtanValue.lo = N3.frac (421018852521) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G029082F02AtanValue.hi = N3.frac (842037705043) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745621004367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (646109376591 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) - (1 : Rat)) = N3.frac (646109376591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (96153372978122053661 : Int) * (646109376591 : Int) * (21627025574329658718363320320000 : Int) = (62125595872016345172817359249651 : Int) * 19669665174960445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) - (1 : Rat))) = N3.frac (62125595872016345172817359249651) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (421018852521 : Int) * (135168909839560366989770752 : Int) = (39630897418126390804921875 : Int) * 3933933034992089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.lo) = N3.frac (39630897418126390804921875) (135168909839560366989770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135168909839560366989770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21627025574329658718363320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((62125595872016345172817359249651 : Int) * 135168909839560366989770752 + (39630897418126390804921875 : Int) * 21627025574329658718363320320000) * (21627025574329658718363320320000 : Int) = (68466539458916567701604859249651 : Int) * 21627025574329658718363320320000 * 135168909839560366989770752 := rfl
  have hBridge57 : ((q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.lo)) = N3.frac (68466539458916567701604859249651) (21627025574329658718363320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((872810502197 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323054688309 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) - (1 : Rat)) = N3.frac (323054688309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (96153372978122053661 : Int) * (323054688309 : Int) * (10813512787164829359181660160000 : Int) = (31062797937306243121613327349249 : Int) * 19669665174960445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) - (1 : Rat))) = N3.frac (31062797937306243121613327349249) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (842037705043 : Int) * (270337819679120733979541504 : Int) = (79261794836346912542890625 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.hi) = N3.frac (79261794836346912542890625) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10813512787164829359181660160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31062797937306243121613327349249 : Int) * 270337819679120733979541504 + (79261794836346912542890625 : Int) * 10813512787164829359181660160000) * (10813512787164829359181660160000 : Int) = (34233269730760119623328952349249 : Int) * 10813512787164829359181660160000 * 270337819679120733979541504 := rfl
  have hBridge77 : ((q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.hi)) = N3.frac (34233269730760119623328952349249) (10813512787164829359181660160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21627025574329658718363320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3480818755678 : Int) * 21627025574329658718363320320000 ≤ (68466539458916567701604859249651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8643671942648956156208192946176 rfl
  have hInt80 : (68466539458916567701604859249651 : Int) * 1099511627776 < ((3480818755678 : Int)+1) * 21627025574329658718363320320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12983353631680702562155127373823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.lo))) = N3.frac (3480818755678) 1099511627776 := root129_rdn_cert (3480818755678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10813512787164829359181660160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3480818755811 : Int)-1) * 10813512787164829359181660160000 < (34233269730760119623328952349249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8321717413230463530061711540223 rfl
  have hInt84 : (34233269730760119623328952349249 : Int) * 1099511627776 ≤ (3480818755811 : Int) * 10813512787164829359181660160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2491795373934365829119948619776 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.hi))) = N3.frac (3480818755811) 1099511627776 := root129_rup_cert (3480818755811 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082F02.g.lo = N3.frac (1740409377839) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3480818755678 : Int) * 549755813888 = (1740409377839 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.lo))) = q11EdgeS002G029082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082F02.g.hi = N3.frac (3480818755811) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3480818755811 : Int) * 1099511627776 = (3480818755811 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082F02AtanValue.hi))) = q11EdgeS002G029082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082F02.l.lo = N3.frac (1745621004367) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745621004367 : Int) * 1099511627776 = (1745621004367 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.lo) = q11EdgeS002G029082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082F02.l.hi = N3.frac (872810502197) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (872810502197 : Int) * 549755813888 = (872810502197 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082F02LogValue.hi) = q11EdgeS002G029082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082F02.a.lo = N3.frac (421018852521) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421018852521 : Int) * 274877906944 = (421018852521 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G029082F02AtanValue.lo = q11EdgeS002G029082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082F02.a.hi = N3.frac (842037705043) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842037705043 : Int) * 549755813888 = (842037705043 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G029082F02AtanValue.hi = q11EdgeS002G029082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082F02_exact : edge (q11EdgeS002G029082X + frequencyEdge 2) q11EdgeS002G029082Y = q11EdgeS002G029082F02 := by
  rw [q11EdgeS002G029082F02U_exact]
  exact q11EdgeS002G029082F02AtU_exact

end Li2Lean.P0.Q11Data
end
