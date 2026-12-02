/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082F03U : Rat := ((1846663319480447030709 : Rat) / 312772648958280205000)
def q11EdgeS000G038082F03LogArgument : Rat := ((3410612227515205210096539325659094789042681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082F03AtanArgument : Rat := ((1846663319480447030709 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082F03U_exact : q11EdgeS000G038082X + frequencyEdge 3 = q11EdgeS000G038082F03U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 2 + (7 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (1846663319480447030709 : Int) * 312772648958280205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G038082X + frequencyEdge 3) = N3.frac (1846663319480447030709) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082F03U = N3.frac (1846663319480447030709) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1846663319480447030709 : Int) * 312772648958280205000 = (1846663319480447030709 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X + frequencyEdge 3) = q11EdgeS000G038082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082F03LogArgument_exact : q11EdgeS000G038082F03U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082F03LogArgument := by
  have hBridge1 : q11EdgeS000G038082F03U = N3.frac (1846663319480447030709) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846663319480447030709 : Int) * (1846663319480447030709 : Int) * (97826729936379579405966631294842025000000 : Int) = (3410165415514543577896383075659094789042681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082F03U * q11EdgeS000G038082F03U) = N3.frac (3410165415514543577896383075659094789042681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03U ^ 2) = (q11EdgeS000G038082F03U * q11EdgeS000G038082F03U) := pow_two q11EdgeS000G038082F03U
  have hBridge8 : (q11EdgeS000G038082F03U ^ 2) = N3.frac (3410165415514543577896383075659094789042681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3410165415514543577896383075659094789042681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (3410612227515205210096539325659094789042681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082F03U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (3410612227515205210096539325659094789042681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082F03LogArgument = N3.frac (3410612227515205210096539325659094789042681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3410612227515205210096539325659094789042681 : Int) * 97826729936379579405966631294842025000000 = (3410612227515205210096539325659094789042681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082F03U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082F03AtanArgument_exact : q11EdgeS000G038082F03U / q11EdgeS000G038082Y = q11EdgeS000G038082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G038082F03U = N3.frac (1846663319480447030709) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1846663319480447030709 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (1846663319480447030709 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082F03U / q11EdgeS000G038082Y) = N3.frac (1846663319480447030709) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082F03AtanArgument = N3.frac (1846663319480447030709) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1846663319480447030709 : Int) * 21137928012500000000 = (1846663319480447030709 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082F03U / q11EdgeS000G038082Y) = q11EdgeS000G038082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082F03LogK : Int := 5
def q11EdgeS000G038082F03LogDown : Rat := ((1197911285477 : Rat) / 1099511627776)
def q11EdgeS000G038082F03LogUp : Rat := ((598955642739 : Rat) / 549755813888)
def q11EdgeS000G038082F03LogY : Rat := ((98399657701 : Rat) / 2297422913253)
theorem q11EdgeS000G038082F03LogK_exact : logRed q11EdgeS000G038082F03LogArgument = q11EdgeS000G038082F03LogK := by
  have hBridge1 : q11EdgeS000G038082F03LogArgument = N3.frac (3410612227515205210096539325659094789042681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26337915241743282793143330008193047667721 : Int) * 3410612227515205210096539325659094789042681 + (-918239992578383707388966153729701145856135 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082F03LogArgument.num = (3410612227515205210096539325659094789042681 : Int) ∧ q11EdgeS000G038082F03LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (26337915241743282793143330008193047667721) (-918239992578383707388966153729701145856135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3410612227515205210096539325659094789042681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3410612227515205210096539325659094789042681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3410612227515205210096539325659094789042681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3130455357964146540990932201434944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3410612227515205210096539325659094789042681 : Int) * 1 * (3130455357964146540990932201434944800000000 : Int) = (3410612227515205210096539325659094789042681 : Int) * 97826729936379579405966631294842025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082F03LogArgument / pow2z (5 : Int)) = N3.frac (3410612227515205210096539325659094789042681) (3130455357964146540990932201434944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3130455357964146540990932201434944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130455357964146540990932201434944799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3410612227515205210096539325659094789042681 : Int) * 3 ≤ (4 : Int) * 3130455357964146540990932201434944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2289984749310970533674110828762494832871957 rfl
  have hBridge42 : (q11EdgeS000G038082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3130455357964146540990932201434944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130455357964146540990932201434944799999999 rfl
  have hInt45 : (2 : Int) * 3130455357964146540990932201434944800000000 ≤ (3410612227515205210096539325659094789042681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3970925966617322548307753574107394767128043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G038082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3410612227515205210096539325659094789042681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G038082F03LogDown_exact : rdn (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK) = q11EdgeS000G038082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogArgument = N3.frac (3410612227515205210096539325659094789042681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130455357964146540990932201434944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3410612227515205210096539325659094789042681 : Int) * 1 * (3130455357964146540990932201434944800000000 : Int) = (3410612227515205210096539325659094789042681 : Int) * 97826729936379579405966631294842025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK) = N3.frac (3410612227515205210096539325659094789042681) (3130455357964146540990932201434944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130455357964146540990932201434944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197911285477 : Int) * 3130455357964146540990932201434944800000000 ≤ (3410612227515205210096539325659094789042681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779563748271357238340446202460845449107456 rfl
  have hInt18 : (3410612227515205210096539325659094789042681 : Int) * 1099511627776 < ((1197911285477 : Int)+1) * 3130455357964146540990932201434944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2350891609692789302650485998974099350892543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK)) = N3.frac (1197911285477) 1099511627776 := root129_rdn_cert (1197911285477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F03LogDown = N3.frac (1197911285477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197911285477 : Int) * 1099511627776 = (1197911285477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK)) = q11EdgeS000G038082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F03LogUp_exact : rup (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK) = q11EdgeS000G038082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogArgument = N3.frac (3410612227515205210096539325659094789042681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130455357964146540990932201434944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3410612227515205210096539325659094789042681 : Int) * 1 * (3130455357964146540990932201434944800000000 : Int) = (3410612227515205210096539325659094789042681 : Int) * 97826729936379579405966631294842025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK) = N3.frac (3410612227515205210096539325659094789042681) (3130455357964146540990932201434944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130455357964146540990932201434944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197911285478 : Int)-1) * 3130455357964146540990932201434944800000000 < (3410612227515205210096539325659094789042681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 779563748271357238340446202460845449107455 rfl
  have hInt18 : (3410612227515205210096539325659094789042681 : Int) * 1099511627776 ≤ (1197911285478 : Int) * 3130455357964146540990932201434944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2350891609692789302650485998974099350892544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK)) = N3.frac (1197911285478) 1099511627776 := root129_rup_cert (1197911285478 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F03LogUp = N3.frac (598955642739) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197911285478 : Int) * 549755813888 = (598955642739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082F03LogArgument / pow2z q11EdgeS000G038082F03LogK)) = q11EdgeS000G038082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F03LogY_exact : logCoordinate q11EdgeS000G038082F03LogDown = q11EdgeS000G038082F03LogY := by
  have hBridge1 : q11EdgeS000G038082F03LogDown = N3.frac (1197911285477) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197911285477 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98399657701 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082F03LogDown - (1 : Rat)) = N3.frac (98399657701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197911285477 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297422913253 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082F03LogDown + (1 : Rat)) = N3.frac (2297422913253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98399657701 : Int) * 1099511627776 * (2297422913253 : Int) = (98399657701 : Int) * 1099511627776 * (2297422913253 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082F03LogDown - (1 : Rat)) / (q11EdgeS000G038082F03LogDown + (1 : Rat))) = N3.frac (98399657701) (2297422913253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082F03LogDown = ((q11EdgeS000G038082F03LogDown - (1 : Rat)) / (q11EdgeS000G038082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082F03LogDown = N3.frac (98399657701) (2297422913253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt23 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98399657701 : Int) * 2297422913253 = (98399657701 : Int) * 2297422913253 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082F03LogDown = q11EdgeS000G038082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082F03LogH0 : Rat := ((526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756 : Rat) / 525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955)
def q11EdgeS000G038082F03LogH1 : Rat := ((33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401 : Rat) / 99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995)
def q11EdgeS000G038082F03LogH2 : Rat := ((3779067626073424708031901163900098909076711465206892177428384849785175938336 : Rat) / 18870576311505389097562815139037848486903765265066534429219241676095724863555)
def q11EdgeS000G038082F03LogH3 : Rat := ((102295224147147924405314172726219788539620413318125 : Rat) / 715044817206126433236822820999127691675395401406079)
def q11EdgeS000G038082F03LogH4 : Rat := ((2153585737017036404107804 : Rat) / 19353224155246305731154033)
def q11EdgeS000G038082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F03LogP1 : Rat := ((9682492635673968605401 : Rat) / 5278152042339901563042009)
def q11EdgeS000G038082F03LogP2 : Rat := ((93750663639880635341487041124336168846370801 : Rat) / 27858888982056874022213876142823156818521898756081)
def q11EdgeS000G038082F03LogP3 : Rat := ((907740110282691548001857575921534928623184509920842426770097296201 : Rat) / 147043451777964070890099858226268949248600768299219748799110974099447206729)
def q11EdgeS000G038082F03LogP4 : Rat := ((8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601 : Rat) / 776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561)
def q11EdgeS000G038082F03LogP5 : Rat := ((85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001 : Rat) / 4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049)
def q11EdgeS000G038082F03LogP6 : Rat := ((823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401 : Rat) / 21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441)
theorem q11EdgeS000G038082F03LogH6_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 6 0 = q11EdgeS000G038082F03LogH6 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082F03LogH5_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 5 1 = q11EdgeS000G038082F03LogH5 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9682492635673968605401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5278152042339901563042009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH6)) = q11EdgeS000G038082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 5 0 q11EdgeS000G038082F03LogH6 q11EdgeS000G038082F03LogH5 q11EdgeS000G038082F03LogH6_exact hBridge32
theorem q11EdgeS000G038082F03LogH4_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 4 2 = q11EdgeS000G038082F03LogH4 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH4 = N3.frac (2153585737017036404107804) (19353224155246305731154033) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58059672465738917193462099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9682492635673968605401 : Int) * (1 : Int) * (58059672465738917193462099 : Int) = (9682492635673968605401 : Int) * 5278152042339901563042009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH5) = N3.frac (9682492635673968605401) (58059672465738917193462099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58059672465738917193462099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19353224155246305731154033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58059672465738917193462099 + (9682492635673968605401 : Int) * 9) * (19353224155246305731154033 : Int) = (2153585737017036404107804 : Int) * 9 * 58059672465738917193462099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH5)) = N3.frac (2153585737017036404107804) (19353224155246305731154033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19353224155246305731154033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19353224155246305731154033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2153585737017036404107804 : Int) * 19353224155246305731154033 = (2153585737017036404107804 : Int) * 19353224155246305731154033 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH5)) = q11EdgeS000G038082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 4 1 q11EdgeS000G038082F03LogH5 q11EdgeS000G038082F03LogH4 q11EdgeS000G038082F03LogH5_exact hBridge32
theorem q11EdgeS000G038082F03LogH3_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 3 3 = q11EdgeS000G038082F03LogH3 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH3 = N3.frac (102295224147147924405314172726219788539620413318125) (715044817206126433236822820999127691675395401406079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F03LogH4 = N3.frac (2153585737017036404107804) (19353224155246305731154033) := rfl
  have hInt19 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19353224155246305731154033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102149259600875204748117545857018241667913628772297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9682492635673968605401 : Int) * (2153585737017036404107804 : Int) * (102149259600875204748117545857018241667913628772297 : Int) = (20852078038959951028089552743078124529540649404 : Int) * 5278152042339901563042009 * 19353224155246305731154033 := rfl
  have hBridge23 : ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH4) = N3.frac (20852078038959951028089552743078124529540649404) (102149259600875204748117545857018241667913628772297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102149259600875204748117545857018241667913628772297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (715044817206126433236822820999127691675395401406079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102149259600875204748117545857018241667913628772297 + (20852078038959951028089552743078124529540649404 : Int) * 7) * (715044817206126433236822820999127691675395401406079 : Int) = (102295224147147924405314172726219788539620413318125 : Int) * 7 * 102149259600875204748117545857018241667913628772297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH4)) = N3.frac (102295224147147924405314172726219788539620413318125) (715044817206126433236822820999127691675395401406079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (715044817206126433236822820999127691675395401406079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (715044817206126433236822820999127691675395401406079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102295224147147924405314172726219788539620413318125 : Int) * 715044817206126433236822820999127691675395401406079 = (102295224147147924405314172726219788539620413318125 : Int) * 715044817206126433236822820999127691675395401406079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH4)) = q11EdgeS000G038082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 3 2 q11EdgeS000G038082F03LogH4 q11EdgeS000G038082F03LogH3 q11EdgeS000G038082F03LogH4_exact hBridge32
theorem q11EdgeS000G038082F03LogH2_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 2 4 = q11EdgeS000G038082F03LogH2 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH2 = N3.frac (3779067626073424708031901163900098909076711465206892177428384849785175938336) (18870576311505389097562815139037848486903765265066534429219241676095724863555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F03LogH3 = N3.frac (102295224147147924405314172726219788539620413318125) (715044817206126433236822820999127691675395401406079) := rfl
  have hInt19 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (715044817206126433236822820999127691675395401406079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3774115262301077819512563027807569697380753053013306885843848335219144972711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9682492635673968605401 : Int) * (102295224147147924405314172726219788539620413318125 : Int) * (3774115262301077819512563027807569697380753053013306885843848335219144972711 : Int) = (990472754469377703867627218505842339191682438717058316907302913206193125 : Int) * 5278152042339901563042009 * 715044817206126433236822820999127691675395401406079 := rfl
  have hBridge23 : ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH3) = N3.frac (990472754469377703867627218505842339191682438717058316907302913206193125) (3774115262301077819512563027807569697380753053013306885843848335219144972711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3774115262301077819512563027807569697380753053013306885843848335219144972711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18870576311505389097562815139037848486903765265066534429219241676095724863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3774115262301077819512563027807569697380753053013306885843848335219144972711 + (990472754469377703867627218505842339191682438717058316907302913206193125 : Int) * 5) * (18870576311505389097562815139037848486903765265066534429219241676095724863555 : Int) = (3779067626073424708031901163900098909076711465206892177428384849785175938336 : Int) * 5 * 3774115262301077819512563027807569697380753053013306885843848335219144972711 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH3)) = N3.frac (3779067626073424708031901163900098909076711465206892177428384849785175938336) (18870576311505389097562815139037848486903765265066534429219241676095724863555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18870576311505389097562815139037848486903765265066534429219241676095724863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18870576311505389097562815139037848486903765265066534429219241676095724863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3779067626073424708031901163900098909076711465206892177428384849785175938336 : Int) * 18870576311505389097562815139037848486903765265066534429219241676095724863555 = (3779067626073424708031901163900098909076711465206892177428384849785175938336 : Int) * 18870576311505389097562815139037848486903765265066534429219241676095724863555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH3)) = q11EdgeS000G038082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 2 3 q11EdgeS000G038082F03LogH3 q11EdgeS000G038082F03LogH2 q11EdgeS000G038082F03LogH3_exact hBridge32
theorem q11EdgeS000G038082F03LogH1_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 1 5 = q11EdgeS000G038082F03LogH1 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH1 = N3.frac (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401) (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F03LogH2 = N3.frac (3779067626073424708031901163900098909076711465206892177428384849785175938336) (18870576311505389097562815139037848486903765265066534429219241676095724863555) := rfl
  have hInt19 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18870576311505389097562815139037848486903765265066534429219241676095724863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9682492635673968605401 : Int) * (3779067626073424708031901163900098909076711465206892177428384849785175938336 : Int) * (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) = (36590794459169841642406682160610871593759211799722184985922206002745332142879166056963735492552736 : Int) * 5278152042339901563042009 * 18870576311505389097562815139037848486903765265066534429219241676095724863555 := rfl
  have hBridge23 : ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH2) = N3.frac (36590794459169841642406682160610871593759211799722184985922206002745332142879166056963735492552736) (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 + (36590794459169841642406682160610871593759211799722184985922206002745332142879166056963735492552736 : Int) * 3) * (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) = (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401 : Int) * 3 * 99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH2)) = N3.frac (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401) (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401 : Int) * 99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 = (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401 : Int) * 99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH2)) = q11EdgeS000G038082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 1 4 q11EdgeS000G038082F03LogH2 q11EdgeS000G038082F03LogH1 q11EdgeS000G038082F03LogH2_exact hBridge32
theorem q11EdgeS000G038082F03LogH0_exact : hsum (q11EdgeS000G038082F03LogY ^ 2) 0 6 = q11EdgeS000G038082F03LogH0 := by
  have hBridge1 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt2 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge6 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge8 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F03LogH0 = N3.frac (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756) (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F03LogH1 = N3.frac (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401) (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995) := rfl
  have hInt19 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9682492635673968605401 : Int) * (33237181094026881822672373557772585589419179948243460779890725387629833977562793289930767582911913401 : Int) * (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) = (321818761173477342329442413984332943564120841990217744479522013291974179608699645622461237299962033442636903548500452878801 : Int) * 5278152042339901563042009 * 99601770898703135943089900626835924153476262209331215784714409544881265936259742371621411542258081995 := rfl
  have hBridge23 : ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH1) = N3.frac (321818761173477342329442413984332943564120841990217744479522013291974179608699645622461237299962033442636903548500452878801) (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 + (321818761173477342329442413984332943564120841990217744479522013291974179608699645622461237299962033442636903548500452878801 : Int) * 1) * (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) = (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756 : Int) * 1 * 525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH1)) = N3.frac (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756) (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756 : Int) * 525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 = (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756 : Int) * 525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F03LogY ^ 2) * q11EdgeS000G038082F03LogH1)) = q11EdgeS000G038082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 0 5 q11EdgeS000G038082F03LogH1 q11EdgeS000G038082F03LogH0 q11EdgeS000G038082F03LogH1_exact hBridge32
theorem q11EdgeS000G038082F03LogP0_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F03LogP0 := by
  have hBridge1 : q11EdgeS000G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082F03LogP1_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F03LogP1 := by
  have hBridge1 : q11EdgeS000G038082F03LogP1 = N3.frac (9682492635673968605401) (5278152042339901563042009) := rfl
  have hBridge2 : q11EdgeS000G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt4 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge8 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge10 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9682492635673968605401 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 1 * 5278152042339901563042009 := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogP0 * (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9682492635673968605401 : Int) * 5278152042339901563042009 = (9682492635673968605401 : Int) * 5278152042339901563042009 := rfl
  have hBridge19 : (q11EdgeS000G038082F03LogP0 * (q11EdgeS000G038082F03LogY ^ 2)) = q11EdgeS000G038082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 0 q11EdgeS000G038082F03LogP0 q11EdgeS000G038082F03LogP1 q11EdgeS000G038082F03LogP0_exact hBridge19
theorem q11EdgeS000G038082F03LogP2_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F03LogP2 := by
  have hBridge1 : q11EdgeS000G038082F03LogP2 = N3.frac (93750663639880635341487041124336168846370801) (27858888982056874022213876142823156818521898756081) := rfl
  have hBridge2 : q11EdgeS000G038082F03LogP1 = N3.frac (9682492635673968605401) (5278152042339901563042009) := rfl
  have hBridge3 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt4 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge8 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge10 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge9.trans hBridge8
  have hInt11 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27858888982056874022213876142823156818521898756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9682492635673968605401 : Int) * (9682492635673968605401 : Int) * (27858888982056874022213876142823156818521898756081 : Int) = (93750663639880635341487041124336168846370801 : Int) * 5278152042339901563042009 * 5278152042339901563042009 := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogP1 * (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (93750663639880635341487041124336168846370801) (27858888982056874022213876142823156818521898756081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27858888982056874022213876142823156818521898756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27858888982056874022213876142823156818521898756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93750663639880635341487041124336168846370801 : Int) * 27858888982056874022213876142823156818521898756081 = (93750663639880635341487041124336168846370801 : Int) * 27858888982056874022213876142823156818521898756081 := rfl
  have hBridge19 : (q11EdgeS000G038082F03LogP1 * (q11EdgeS000G038082F03LogY ^ 2)) = q11EdgeS000G038082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 1 q11EdgeS000G038082F03LogP1 q11EdgeS000G038082F03LogP2 q11EdgeS000G038082F03LogP1_exact hBridge19
theorem q11EdgeS000G038082F03LogP3_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F03LogP3 := by
  have hBridge1 : q11EdgeS000G038082F03LogP3 = N3.frac (907740110282691548001857575921534928623184509920842426770097296201) (147043451777964070890099858226268949248600768299219748799110974099447206729) := rfl
  have hBridge2 : q11EdgeS000G038082F03LogP2 = N3.frac (93750663639880635341487041124336168846370801) (27858888982056874022213876142823156818521898756081) := rfl
  have hBridge3 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt4 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge8 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge10 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge9.trans hBridge8
  have hInt11 : (27858888982056874022213876142823156818521898756081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147043451777964070890099858226268949248600768299219748799110974099447206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93750663639880635341487041124336168846370801 : Int) * (9682492635673968605401 : Int) * (147043451777964070890099858226268949248600768299219748799110974099447206729 : Int) = (907740110282691548001857575921534928623184509920842426770097296201 : Int) * 27858888982056874022213876142823156818521898756081 * 5278152042339901563042009 := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogP2 * (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (907740110282691548001857575921534928623184509920842426770097296201) (147043451777964070890099858226268949248600768299219748799110974099447206729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147043451777964070890099858226268949248600768299219748799110974099447206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147043451777964070890099858226268949248600768299219748799110974099447206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (907740110282691548001857575921534928623184509920842426770097296201 : Int) * 147043451777964070890099858226268949248600768299219748799110974099447206729 = (907740110282691548001857575921534928623184509920842426770097296201 : Int) * 147043451777964070890099858226268949248600768299219748799110974099447206729 := rfl
  have hBridge19 : (q11EdgeS000G038082F03LogP2 * (q11EdgeS000G038082F03LogY ^ 2)) = q11EdgeS000G038082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 2 q11EdgeS000G038082F03LogP2 q11EdgeS000G038082F03LogP3 q11EdgeS000G038082F03LogP2_exact hBridge19
theorem q11EdgeS000G038082F03LogP4_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F03LogP4 := by
  have hBridge1 : q11EdgeS000G038082F03LogP4 = N3.frac (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601) (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561) := rfl
  have hBridge2 : q11EdgeS000G038082F03LogP3 = N3.frac (907740110282691548001857575921534928623184509920842426770097296201) (147043451777964070890099858226268949248600768299219748799110974099447206729) := rfl
  have hBridge3 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt4 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge8 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge10 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge9.trans hBridge8
  have hInt11 : (147043451777964070890099858226268949248600768299219748799110974099447206729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (907740110282691548001857575921534928623184509920842426770097296201 : Int) * (9682492635673968605401 : Int) * (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 : Int) = (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601 : Int) * 147043451777964070890099858226268949248600768299219748799110974099447206729 * 5278152042339901563042009 := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogP3 * (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601) (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601 : Int) * 776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 = (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601 : Int) * 776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 := rfl
  have hBridge19 : (q11EdgeS000G038082F03LogP3 * (q11EdgeS000G038082F03LogY ^ 2)) = q11EdgeS000G038082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 3 q11EdgeS000G038082F03LogP3 q11EdgeS000G038082F03LogP4 q11EdgeS000G038082F03LogP3_exact hBridge19
theorem q11EdgeS000G038082F03LogP5_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F03LogP5 := by
  have hBridge1 : q11EdgeS000G038082F03LogP5 = N3.frac (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001) (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049) := rfl
  have hBridge2 : q11EdgeS000G038082F03LogP4 = N3.frac (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601) (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561) := rfl
  have hBridge3 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt4 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge8 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge10 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge9.trans hBridge8
  have hInt11 : (776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8789186932918037017698510507654677082890498080802118971383849727972910923204668785381601 : Int) * (9682492635673968605401 : Int) * (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 : Int) = (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001 : Int) * 776117695314569890465635589300020188208905939293489993127644749700373500802023966532114895134478561 * 5278152042339901563042009 := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogP4 * (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001) (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001 : Int) * 4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 = (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001 : Int) * 4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 := rfl
  have hBridge19 : (q11EdgeS000G038082F03LogP4 * (q11EdgeS000G038082F03LogY ^ 2)) = q11EdgeS000G038082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 4 q11EdgeS000G038082F03LogP4 q11EdgeS000G038082F03LogP5 q11EdgeS000G038082F03LogP4_exact hBridge19
theorem q11EdgeS000G038082F03LogP6_exact : (q11EdgeS000G038082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F03LogP6 := by
  have hBridge1 : q11EdgeS000G038082F03LogP6 = N3.frac (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401) (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441) := rfl
  have hBridge2 : q11EdgeS000G038082F03LogP5 = N3.frac (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001) (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049) := rfl
  have hBridge3 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hInt4 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge8 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge10 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge9.trans hBridge8
  have hInt11 : (4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85101237751540768542310654589093280259909499427698855702330371883633721321656712105690397377984389201574627001 : Int) * (9682492635673968605401 : Int) * (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 : Int) = (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401 : Int) * 4096467198620734517454894827196253008156135029442528091905552396274331211474091399580974582515581648709209534703595152869049 * 5278152042339901563042009 := rfl
  have hBridge15 : (q11EdgeS000G038082F03LogP5 * (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401) (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401 : Int) * 21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 = (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401 : Int) * 21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 := rfl
  have hBridge19 : (q11EdgeS000G038082F03LogP5 * (q11EdgeS000G038082F03LogY ^ 2)) = q11EdgeS000G038082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03LogY ^ 2) 5 q11EdgeS000G038082F03LogP5 q11EdgeS000G038082F03LogP6 q11EdgeS000G038082F03LogP5_exact hBridge19
def q11EdgeS000G038082F03LogPositive : QI := ⟨((3904859736037 : Rat) / 1099511627776), ((3904859736039 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F03LogPositive_exact : logPos q11EdgeS000G038082F03LogArgument q11EdgeS000G038082F03LogK = q11EdgeS000G038082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082F03LogArgument q11EdgeS000G038082F03LogK q11EdgeS000G038082F03LogDown q11EdgeS000G038082F03LogUp q11EdgeS000G038082F03LogY q11EdgeS000G038082F03LogH0 q11EdgeS000G038082F03LogP6 q11EdgeS000G038082F03LogPositive
    q11EdgeS000G038082F03LogDown_exact q11EdgeS000G038082F03LogUp_exact q11EdgeS000G038082F03LogY_exact q11EdgeS000G038082F03LogH0_exact q11EdgeS000G038082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03LogDown = N3.frac (1197911285477) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F03LogUp = N3.frac (598955642739) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082F03LogY = N3.frac (98399657701) (2297422913253) := rfl
  have hBridge7 : q11EdgeS000G038082F03LogH0 = N3.frac (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756) (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955) := rfl
  have hBridge8 : q11EdgeS000G038082F03LogP6 = N3.frac (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401) (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197911285477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197911285476 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297422913253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297422913252 rfl
  have hInt15 : (0 : Int) * 2297422913253 ≤ (98399657701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98399657701 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G038082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98399657701 : Int) * (526035109250834407082374278570836802323601449620447989539025412868497812985450429258514199326799606951124527190509878404406756 : Int) * (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) = (51761674688990244205538919121737160829775784076199478540913729407400385323835435132341312453605165959811993712571639250652756840371827956 : Int) * 2297422913253 * 525713290489660929740044836156852469380037328778457771794545890855205838805841729612891738089499644917681890286961377951527955 := rfl
  have hBridge21 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0) = N3.frac (51761674688990244205538919121737160829775784076199478540913729407400385323835435132341312453605165959811993712571639250652756840371827956) (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51761674688990244205538919121737160829775784076199478540913729407400385323835435132341312453605165959811993712571639250652756840371827956 : Int) * (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) = (103523349377980488411077838243474321659551568152398957081827458814800770647670870264682624907210331919623987425143278501305513680743655912 : Int) * 1 * 1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) = N3.frac (103523349377980488411077838243474321659551568152398957081827458814800770647670870264682624907210331919623987425143278501305513680743655912) (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49674365240582483302523177427739268564521520799629281385547171745677303587014520223985719274456415320195751274215897622481061853327578497090636706038427140131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98399657701 : Int) * (823992107816033013838467463654381480980079232777102533475499783508397720858761901577115466999300270826337502190588692868090729032401 : Int) * (49674365240582483302523177427739268564521520799629281385547171745677303587014520223985719274456415320195751274215897622481061853327578497090636706038427140131573 : Int) = (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * 2297422913253 * 21621776710778445080605945372298967919856330742491219207099852445095310546511210256967774517639960687217556805288924943677953055470835018200462879441 := rfl
  have hBridge31 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) = N3.frac (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101) (49674365240582483302523177427739268564521520799629281385547171745677303587014520223985719274456415320195751274215897622481061853327578497090636706038427140131573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297422913253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98399657701 : Int) * (98399657701 : Int) * (5278152042339901563042009 : Int) = (9682492635673968605401 : Int) * 2297422913253 * 2297422913253 := rfl
  have hBridge36 : (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) = N3.frac (9682492635673968605401) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G038082F03LogY ^ 2) = (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogY) := pow_two q11EdgeS000G038082F03LogY
  have hBridge38 : (q11EdgeS000G038082F03LogY ^ 2) = N3.frac (9682492635673968605401) (5278152042339901563042009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5278152042339901563042009 - (9682492635673968605401 : Int) * 1) * (5278152042339901563042009 : Int) = (5268469549704227594436608 : Int) * 1 * 5278152042339901563042009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2)) = N3.frac (5268469549704227594436608) (5278152042339901563042009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49674365240582483302523177427739268564521520799629281385547171745677303587014520223985719274456415320195751274215897622481061853327578497090636706038427140131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5278152042339901563042009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49583240227175234939316076262613399658747330462450554742724011728627164645322803391882556671759682001645422864309043202841634118697050729671278434365558935781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5268469549704227594436608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * 5278152042339901563042009 * (49583240227175234939316076262613399658747330462450554742724011728627164645322803391882556671759682001645422864309043202841634118697050729671278434365558935781376 : Int) = (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * 49674365240582483302523177427739268564521520799629281385547171745677303587014520223985719274456415320195751274215897622481061853327578497090636706038427140131573 * (5268469549704227594436608 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))) = N3.frac (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101) (49583240227175234939316076262613399658747330462450554742724011728627164645322803391882556671759682001645422864309043202841634118697050729671278434365558935781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49583240227175234939316076262613399658747330462450554742724011728627164645322803391882556671759682001645422864309043202841634118697050729671278434365558935781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * (24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 : Int) = (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * 1 * 49583240227175234939316076262613399658747330462450554742724011728627164645322803391882556671759682001645422864309043202841634118697050729671278434365558935781376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2)))) = N3.frac (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101) (24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G038082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G038082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G038082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G038082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598955642739 : Int) * 1099511627776 - (1197911285477 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G038082F03LogUp - q11EdgeS000G038082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197911285477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197911285477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197911285477 : Int) = (1 : Int) * 1099511627776 * (1197911285477 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G038082F03LogUp - q11EdgeS000G038082F03LogDown) / q11EdgeS000G038082F03LogDown) = N3.frac (1) (1197911285477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((103523349377980488411077838243474321659551568152398957081827458814800770647670870264682624907210331919623987425143278501305513680743655912 : Int) * 24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 - (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * 1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615) * (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) = (818114420821923409199571632660680400578899449467043957446888628495983324476183185463379261805295914028394782153462977097159274442639143586350157861267127577150859 : Int) * 1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 * 24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) = N3.frac (818114420821923409199571632660680400578899449467043957446888628495983324476183185463379261805295914028394782153462977097159274442639143586350157861267127577150859) (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G038082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((818114420821923409199571632660680400578899449467043957446888628495983324476183185463379261805295914028394782153462977097159274442639143586350157861267127577150859 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880) * (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 : Int) = (646548833247593175021501131712979628277779799139545936687083214923455594458951023793608559037479734676418935868967310424211412279265903191565543446387440161719146742439925648671 : Int) * 9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogK : Rat) * L2.lo)) = N3.frac (646548833247593175021501131712979628277779799139545936687083214923455594458951023793608559037479734676418935868967310424211412279265903191565543446387440161719146742439925648671) (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((103523349377980488411077838243474321659551568152398957081827458814800770647670870264682624907210331919623987425143278501305513680743655912 : Int) * 24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 + (81080541357423135241420594530016796297313238505125588924569072567125940591470718881848014007683908255828206631053265041901147682199801338170101 : Int) * 1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615) * (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) = (818114420821923471631588477876494536472757237579977106378082277442686796394369062150353517237749453051365568070072334084878380353653225850233873155114157968128629 : Int) * 1207785759372577472079546355458315068662012338684092629904664674344767169790292425082086056867272938675889783754590733094494555798769487615 * 24791620113587617469658038131306699829373665231225277371362005864313582322661401695941278335879841000822711432154521601420817059348525364835639217182779467890688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) = N3.frac (818114420821923471631588477876494536472757237579977106378082277442686796394369062150353517237749453051365568070072334084878380353653225850233873155114157968128629) (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197911285477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((818114420821923471631588477876494536472757237579977106378082277442686796394369062150353517237749453051365568070072334084878380353653225850233873155114157968128629 : Int) * 1197911285477 + (1 : Int) * 9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880) * (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) = (818114420829891318549342967305191631703030959401930136735376337250751051945074621532856611218939734876188659501985949698205452540797703026255523750466378700094069 : Int) * 9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 * 1197911285477 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogUp - q11EdgeS000G038082F03LogDown) / q11EdgeS000G038082F03LogDown)) = N3.frac (818114420829891318549342967305191631703030959401930136735376337250751051945074621532856611218939734876188659501985949698205452540797703026255523750466378700094069) (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G038082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((818114420829891318549342967305191631703030959401930136735376337250751051945074621532856611218939734876188659501985949698205452540797703026255523750466378700094069 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880) * (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 : Int) = (646548833247745150832457995180447268100801177338887740742488488634180928367199225113461025532703104639349249706878757310801032823795932746364440974624690727252819370710587011809 : Int) * 9544773743731232725818344680553079434308861114021731787974372257760729194224639652937392159313738785316743901379490816547014567849182265461721098615370095137914880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogUp - q11EdgeS000G038082F03LogDown) / q11EdgeS000G038082F03LogDown)) + ((q11EdgeS000G038082F03LogK : Rat) * L2.hi)) = N3.frac (646548833247745150832457995180447268100801177338887740742488488634180928367199225113461025532703104639349249706878757310801032823795932746364440974624690727252819370710587011809) (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904859736037 : Int) * 182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 ≤ (646548833247593175021501131712979628277779799139545936687083214923455594458951023793608559037479734676418935868967310424211412279265903191565543446387440161719146742439925648671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30458368608233041698121238252972936800097773225045306341973835174233990814954391402569357185104830031916428558946693918472376972931952627272898073235097754730471862663901085696 rfl
  have hInt114 : (646548833247593175021501131712979628277779799139545936687083214923455594458951023793608559037479734676418935868967310424211412279265903191565543446387440161719146742439925648671 : Int) * 1099511627776 < ((3904859736037 : Int)+1) * 182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151593742897871098122327535713875044353559398291787651650091065372044565898619820727736737162157338572300030741656997498211097908224630499972453691737018622869528137336098914303 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogK : Rat) * L2.lo))) = N3.frac (3904859736037) 1099511627776 := root129_rdn_cert (3904859736037 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904859736039 : Int)-1) * 182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 < (646548833247745150832457995180447268100801177338887740742488488634180928367199225113461025532703104639349249706878757310801032823795932746364440974624690727252819370710587011809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15505428389887509112404746701241058051667390471302937404340569727063099916517239603812499495616808204252755675863952724173190802099783102389839536967935026501503150597324406783 rfl
  have hInt118 : (646548833247745150832457995180447268100801177338887740742488488634180928367199225113461025532703104639349249706878757310801032823795932746364440974624690727252819370710587011809 : Int) * 1099511627776 ≤ (3904859736039 : Int) * 182052111506104139820448773966847981153657171516832957992064900546278556713574212130306094347262168604216459300603691416683474881156583127245351764972116377600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166546683116216630708044027265606923101989781045530020587724330819215456797056972526493594851645360399963703624739738692510284079056800024855512228004181351098496849402675593216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogUp - q11EdgeS000G038082F03LogDown) / q11EdgeS000G038082F03LogDown)) + ((q11EdgeS000G038082F03LogK : Rat) * L2.hi))) = N3.frac (3904859736039) 1099511627776 := root129_rup_cert (3904859736039 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G038082F03LogPositive.lo = N3.frac (3904859736037) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G038082F03LogPositive.hi = N3.frac (3904859736039) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904859736037 : Int) * 1099511627776 = (3904859736037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogK : Rat) * L2.lo))) = q11EdgeS000G038082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904859736039 : Int) * 1099511627776 = (3904859736039 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F03LogY * q11EdgeS000G038082F03LogP6) / ((1 : Rat) - (q11EdgeS000G038082F03LogY ^ 2))))) + ((q11EdgeS000G038082F03LogUp - q11EdgeS000G038082F03LogDown) / q11EdgeS000G038082F03LogDown)) + ((q11EdgeS000G038082F03LogK : Rat) * L2.hi))) = q11EdgeS000G038082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G038082F03LogValue : QI := ⟨((3904859736037 : Rat) / 1099511627776), ((3904859736039 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F03LogValue_exact : logI q11EdgeS000G038082F03LogArgument = q11EdgeS000G038082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082F03LogArgument q11EdgeS000G038082F03LogK q11EdgeS000G038082F03LogPositive q11EdgeS000G038082F03LogValue q11EdgeS000G038082F03LogK_exact q11EdgeS000G038082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03LogArgument = N3.frac (3410612227515205210096539325659094789042681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (3410612227515205210096539325659094789042681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3410612227515205210096539325659094789042680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F03LogPositive.lo = N3.frac (3904859736037) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082F03LogPositive.hi = N3.frac (3904859736039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082F03LogValue.lo = N3.frac (3904859736037) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082F03LogValue.hi = N3.frac (3904859736039) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904859736037 : Int) * 1099511627776 = (3904859736037 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082F03LogPositive.lo = q11EdgeS000G038082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904859736039 : Int) * 1099511627776 = (3904859736039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082F03LogPositive.hi = q11EdgeS000G038082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082F03AtanMagnitude : Rat := ((1846663319480447030709 : Rat) / 21137928012500000000)
def q11EdgeS000G038082F03AtanReduced : Rat := ((21137928012500000000 : Rat) / 1846663319480447030709)
def q11EdgeS000G038082F03AtanRatio : Rat := ((21137928012500000000 : Rat) / 1846663319480447030709)
def q11EdgeS000G038082F03AtanDown : Rat := ((786601075 : Rat) / 68719476736)
def q11EdgeS000G038082F03AtanUp : Rat := ((12585617201 : Rat) / 1099511627776)
def q11EdgeS000G038082F03AtanIndex : Nat := 0
theorem q11EdgeS000G038082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082F03AtanArgument = q11EdgeS000G038082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082F03AtanArgument = N3.frac (1846663319480447030709) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (1846663319480447030709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846663319480447030709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082F03AtanMagnitude = N3.frac (1846663319480447030709) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1846663319480447030709 : Int) * 21137928012500000000 = (1846663319480447030709 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082F03AtanArgument = q11EdgeS000G038082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082F03AtanMagnitude = q11EdgeS000G038082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G038082F03AtanMagnitude = N3.frac (1846663319480447030709) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (1846663319480447030709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1825525391467947030708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (1846663319480447030709 : Int) = (21137928012500000000 : Int) * 1 * (1846663319480447030709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082F03AtanMagnitude) = N3.frac (21137928012500000000) (1846663319480447030709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082F03AtanReduced = N3.frac (21137928012500000000) (1846663319480447030709) := rfl
  have hInt14 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 1846663319480447030709 = (21137928012500000000 : Int) * 1846663319480447030709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082F03AtanMagnitude) = q11EdgeS000G038082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082F03AtanIndex_exact : atIdx q11EdgeS000G038082F03AtanReduced = q11EdgeS000G038082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G038082F03AtanReduced = N3.frac (21137928012500000000) (1846663319480447030709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1846663319480447030709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846663319480447030708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 1846663319480447030709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1677559895380447030708 rfl
  have hBridge13 : q11EdgeS000G038082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082F03AtanIndex]
theorem q11EdgeS000G038082F03AtanRatio_exact : (q11EdgeS000G038082F03AtanReduced - (q11EdgeS000G038082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082F03AtanReduced * ((q11EdgeS000G038082F03AtanIndex : Rat) / 4)) = q11EdgeS000G038082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G038082F03AtanReduced = N3.frac (21137928012500000000) (1846663319480447030709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 1846663319480447030709) * (1846663319480447030709 : Int) = (21137928012500000000 : Int) * 1846663319480447030709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082F03AtanReduced - ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (1846663319480447030709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1846663319480447030709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082F03AtanReduced * ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082F03AtanReduced * ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (1846663319480447030709 : Int) = (21137928012500000000 : Int) * 1846663319480447030709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F03AtanReduced - ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F03AtanReduced * ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (1846663319480447030709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082F03AtanRatio = N3.frac (21137928012500000000) (1846663319480447030709) := rfl
  have hInt35 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1846663319480447030709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 1846663319480447030709 = (21137928012500000000 : Int) * 1846663319480447030709 := rfl
  have hBridge38 : ((q11EdgeS000G038082F03AtanReduced - ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F03AtanReduced * ((q11EdgeS000G038082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082F03AtanDown_exact : rdn q11EdgeS000G038082F03AtanRatio = q11EdgeS000G038082F03AtanDown := by
  have hBridge1 : q11EdgeS000G038082F03AtanRatio = N3.frac (21137928012500000000) (1846663319480447030709) := rfl
  have hInt2 : 0 < (1846663319480447030709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12585617200 : Int) * 1846663319480447030709 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573574261819881405200 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((12585617200 : Int)+1) * 1846663319480447030709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273089057660565625508 rfl
  have hBridge5 : (rdn q11EdgeS000G038082F03AtanRatio) = N3.frac (12585617200) 1099511627776 := root129_rdn_cert (12585617200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12585617200 : Int) * 68719476736 = (786601075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082F03AtanRatio) = q11EdgeS000G038082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082F03AtanUp_exact : rup q11EdgeS000G038082F03AtanRatio = q11EdgeS000G038082F03AtanUp := by
  have hBridge1 : q11EdgeS000G038082F03AtanRatio = N3.frac (21137928012500000000) (1846663319480447030709) := rfl
  have hInt2 : 0 < (1846663319480447030709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12585617201 : Int)-1) * 1846663319480447030709 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573574261819881405199 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (12585617201 : Int) * 1846663319480447030709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1273089057660565625509 rfl
  have hBridge5 : (rup q11EdgeS000G038082F03AtanRatio) = N3.frac (12585617201) 1099511627776 := root129_rup_cert (12585617201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F03AtanUp = N3.frac (12585617201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12585617201 : Int) * 1099511627776 = (12585617201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082F03AtanRatio) = q11EdgeS000G038082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082F03AtanH0 : Rat := ((1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993 : Rat) / (693 * 2 ^ 360))
def q11EdgeS000G038082F03AtanH1 : Rat := ((114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311 : Rat) / (693 * 2 ^ 288))
def q11EdgeS000G038082F03AtanH2 : Rat := ((72974588618744119508188444966643002776491392099378270005973977460573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G038082F03AtanH3 : Rat := ((2207548810706641120847151910702534115705040559 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G038082F03AtanH4 : Rat := ((51940462640305376950031 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G038082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F03AtanP1 : Rat := ((618741251191155625 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G038082F03AtanP2 : Rat := ((382840735925596742132914222969140625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G038082F03AtanP3 : Rat := ((236879355953546531300161153336000056070477306884765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G038082F03AtanP4 : Rat := ((146567029084052500000270026673983865895781198747177929300171051025390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G038082F03AtanP5 : Rat := ((90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G038082F03AtanP6 : Rat := ((56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G038082F03AtanH6_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 6 0 = q11EdgeS000G038082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082F03AtanH5_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 5 1 = q11EdgeS000G038082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-618741251191155625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH6)) = q11EdgeS000G038082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F03AtanDown ^ 2) 5 0 q11EdgeS000G038082F03AtanH6 q11EdgeS000G038082F03AtanH5 q11EdgeS000G038082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b695c4cfda41e186 : q11EdgeS000G038082F03AtanH4 = N3.frac (51940462640305376950031) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanH4_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 4 2 = q11EdgeS000G038082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH4 = N3.frac (51940462640305376950031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b695c4cfda41e186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-618741251191155625 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-618741251191155625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH5) = N3.frac (-618741251191155625) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-618741251191155625 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51940462640305376950031 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH5)) = N3.frac (51940462640305376950031) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51940462640305376950031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51940462640305376950031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH5)) = q11EdgeS000G038082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F03AtanDown ^ 2) 4 1 q11EdgeS000G038082F03AtanH5 q11EdgeS000G038082F03AtanH4 q11EdgeS000G038082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c65f781c331e989 : q11EdgeS000G038082F03AtanH3 = N3.frac (2207548810706641120847151910702534115705040559) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanH3_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 3 3 = q11EdgeS000G038082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH3 = N3.frac (2207548810706641120847151910702534115705040559) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1c65f781c331e989
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F03AtanH4 = N3.frac (51940462640305376950031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b695c4cfda41e186
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-618741251191155625 : Int) * (51940462640305376950031 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-32137706841510023554885469950524769574375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH4) = N3.frac (-32137706841510023554885469950524769574375) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-32137706841510023554885469950524769574375 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207548810706641120847151910702534115705040559 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH4)) = N3.frac (2207548810706641120847151910702534115705040559) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207548810706641120847151910702534115705040559 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207548810706641120847151910702534115705040559 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH4)) = q11EdgeS000G038082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F03AtanDown ^ 2) 3 2 q11EdgeS000G038082F03AtanH4 q11EdgeS000G038082F03AtanH3 q11EdgeS000G038082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a005eb60543fc17e : q11EdgeS000G038082F03AtanH2 = N3.frac (72974588618744119508188444966643002776491392099378270005973977460573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanH2_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 2 4 = q11EdgeS000G038082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH2 = N3.frac (72974588618744119508188444966643002776491392099378270005973977460573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a005eb60543fc17e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F03AtanH3 = N3.frac (2207548810706641120847151910702534115705040559) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1c65f781c331e989
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618741251191155625 : Int) * (2207548810706641120847151910702534115705040559 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-1365901513202174693749643628121364100581802640452818652705994375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH3) = N3.frac (-1365901513202174693749643628121364100581802640452818652705994375) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-1365901513202174693749643628121364100581802640452818652705994375 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72974588618744119508188444966643002776491392099378270005973977460573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH3)) = N3.frac (72974588618744119508188444966643002776491392099378270005973977460573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72974588618744119508188444966643002776491392099378270005973977460573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72974588618744119508188444966643002776491392099378270005973977460573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH3)) = q11EdgeS000G038082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F03AtanDown ^ 2) 2 3 q11EdgeS000G038082F03AtanH3 q11EdgeS000G038082F03AtanH2 q11EdgeS000G038082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_827f4302de5f4fd8 : q11EdgeS000G038082F03AtanH1 = N3.frac (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanH1_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 1 5 = q11EdgeS000G038082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH1 = N3.frac (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_827f4302de5f4fd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F03AtanH2 = N3.frac (72974588618744119508188444966643002776491392099378270005973977460573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a005eb60543fc17e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618741251191155625 : Int) * (72974588618744119508188444966643002776491392099378270005973977460573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-9030477653424320329984788412413559924739900937183554893917766320362290118406948934625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH2) = N3.frac (-9030477653424320329984788412413559924739900937183554893917766320362290118406948934625) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-9030477653424320329984788412413559924739900937183554893917766320362290118406948934625 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH2)) = N3.frac (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH2)) = q11EdgeS000G038082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F03AtanDown ^ 2) 1 4 q11EdgeS000G038082F03AtanH2 q11EdgeS000G038082F03AtanH1 q11EdgeS000G038082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_677046be98c58114 : q11EdgeS000G038082F03AtanH0 = N3.frac (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanH0_exact : hsum (-q11EdgeS000G038082F03AtanDown ^ 2) 0 6 = q11EdgeS000G038082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge8 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (-618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F03AtanH0 = N3.frac (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_677046be98c58114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F03AtanH1 = N3.frac (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_827f4302de5f4fd8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618741251191155625 : Int) * (114872637133007290017563314533503200503280630933250139173853260895999481519776802799201311 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-71076439227304534764145153859029828058627074919413412164793836772335003835760921094347005568563137105024375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH1) = N3.frac (-71076439227304534764145153859029828058627074919413412164793836772335003835760921094347005568563137105024375) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-71076439227304534764145153859029828058627074919413412164793836772335003835760921094347005568563137105024375 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH1)) = N3.frac (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F03AtanDown ^ 2)) * q11EdgeS000G038082F03AtanH1)) = q11EdgeS000G038082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F03AtanDown ^ 2) 0 5 q11EdgeS000G038082F03AtanH1 q11EdgeS000G038082F03AtanH0 q11EdgeS000G038082F03AtanH1_exact hBridge33
theorem q11EdgeS000G038082F03AtanP0_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd1575dff9af3d06 : q11EdgeS000G038082F03AtanP1 = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanP1_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP1 = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bd1575dff9af3d06
  have hBridge2 : q11EdgeS000G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge10 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (618741251191155625 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03AtanP0 * (q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618741251191155625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (618741251191155625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F03AtanP0 * (q11EdgeS000G038082F03AtanDown ^ 2)) = q11EdgeS000G038082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03AtanDown ^ 2) 0 q11EdgeS000G038082F03AtanP0 q11EdgeS000G038082F03AtanP1 q11EdgeS000G038082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_10dff81e0ed716fd : q11EdgeS000G038082F03AtanP2 = N3.frac (382840735925596742132914222969140625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanP2_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP2 = N3.frac (382840735925596742132914222969140625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_10dff81e0ed716fd
  have hBridge2 : q11EdgeS000G038082F03AtanP1 = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bd1575dff9af3d06
  have hBridge3 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge10 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (618741251191155625 : Int) * (618741251191155625 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (382840735925596742132914222969140625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03AtanP1 * (q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (382840735925596742132914222969140625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382840735925596742132914222969140625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (382840735925596742132914222969140625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F03AtanP1 * (q11EdgeS000G038082F03AtanDown ^ 2)) = q11EdgeS000G038082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03AtanDown ^ 2) 1 q11EdgeS000G038082F03AtanP1 q11EdgeS000G038082F03AtanP2 q11EdgeS000G038082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf8e030f53ff09b5 : q11EdgeS000G038082F03AtanP3 = N3.frac (236879355953546531300161153336000056070477306884765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanP3_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP3 = N3.frac (236879355953546531300161153336000056070477306884765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_cf8e030f53ff09b5
  have hBridge2 : q11EdgeS000G038082F03AtanP2 = N3.frac (382840735925596742132914222969140625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_10dff81e0ed716fd
  have hBridge3 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge10 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382840735925596742132914222969140625 : Int) * (618741251191155625 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (236879355953546531300161153336000056070477306884765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03AtanP2 * (q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (236879355953546531300161153336000056070477306884765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236879355953546531300161153336000056070477306884765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (236879355953546531300161153336000056070477306884765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F03AtanP2 * (q11EdgeS000G038082F03AtanDown ^ 2)) = q11EdgeS000G038082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03AtanDown ^ 2) 2 q11EdgeS000G038082F03AtanP2 q11EdgeS000G038082F03AtanP3 q11EdgeS000G038082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7b30a01705c8ca7 : q11EdgeS000G038082F03AtanP4 = N3.frac (146567029084052500000270026673983865895781198747177929300171051025390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanP4_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP4 = N3.frac (146567029084052500000270026673983865895781198747177929300171051025390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b7b30a01705c8ca7
  have hBridge2 : q11EdgeS000G038082F03AtanP3 = N3.frac (236879355953546531300161153336000056070477306884765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_cf8e030f53ff09b5
  have hBridge3 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge10 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236879355953546531300161153336000056070477306884765625 : Int) * (618741251191155625 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (146567029084052500000270026673983865895781198747177929300171051025390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03AtanP3 * (q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (146567029084052500000270026673983865895781198747177929300171051025390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146567029084052500000270026673983865895781198747177929300171051025390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (146567029084052500000270026673983865895781198747177929300171051025390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F03AtanP3 * (q11EdgeS000G038082F03AtanDown ^ 2)) = q11EdgeS000G038082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03AtanDown ^ 2) 3 q11EdgeS000G038082F03AtanP3 q11EdgeS000G038082F03AtanP4 q11EdgeS000G038082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_04645cea0af38177 : q11EdgeS000G038082F03AtanP5 = N3.frac (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanP5_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP5 = N3.frac (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_04645cea0af38177
  have hBridge2 : q11EdgeS000G038082F03AtanP4 = N3.frac (146567029084052500000270026673983865895781198747177929300171051025390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b7b30a01705c8ca7
  have hBridge3 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge10 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146567029084052500000270026673983865895781198747177929300171051025390625 : Int) * (618741251191155625 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03AtanP4 * (q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F03AtanP4 * (q11EdgeS000G038082F03AtanDown ^ 2)) = q11EdgeS000G038082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03AtanDown ^ 2) 4 q11EdgeS000G038082F03AtanP4 q11EdgeS000G038082F03AtanP5 q11EdgeS000G038082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_74e8b3380ed56c38 : q11EdgeS000G038082F03AtanP6 = N3.frac (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanP6_exact : (q11EdgeS000G038082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G038082F03AtanP6 = N3.frac (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_74e8b3380ed56c38
  have hBridge2 : q11EdgeS000G038082F03AtanP5 = N3.frac (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_04645cea0af38177
  have hBridge3 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (786601075 : Int) * (786601075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (618741251191155625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F03AtanDown ^ 2) = (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanDown) := pow_two q11EdgeS000G038082F03AtanDown
  have hBridge10 : (q11EdgeS000G038082F03AtanDown ^ 2) = N3.frac (618741251191155625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90687066958837140048799809812428263455803951660332744604543404687015037941837310791015625 : Int) * (618741251191155625 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F03AtanP5 * (q11EdgeS000G038082F03AtanDown ^ 2)) = N3.frac (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F03AtanP5 * (q11EdgeS000G038082F03AtanDown ^ 2)) = q11EdgeS000G038082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F03AtanDown ^ 2) 5 q11EdgeS000G038082F03AtanP5 q11EdgeS000G038082F03AtanP6 q11EdgeS000G038082F03AtanP5_exact hBridge19
def q11EdgeS000G038082F03AtanSeries : QI := ⟨((6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Rat) / (693 * 2 ^ 468)), ((6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Rat) / (693 * 2 ^ 468))⟩
def q11EdgeS000G038082F03AtanShifted : QI := ⟨((6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Rat) / (693 * 2 ^ 468)), ((6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Rat) / (693 * 2 ^ 468))⟩
def q11EdgeS000G038082F03AtanPositive : QI := ⟨((78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309 : Rat) / (66089630126953125 * 2 ^ 468)), ((78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363 : Rat) / (66089630126953125 * 2 ^ 468))⟩
def q11EdgeS000G038082F03AtanValue : QI := ⟨((1714523758605 : Rat) / 1099511627776), ((1714523758607 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a91aa05a92788c33 : q11EdgeS000G038082F03AtanSeries.lo = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48f9fc708b8b2c92 : q11EdgeS000G038082F03AtanSeries.hi = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanSeries_exact : atser q11EdgeS000G038082F03AtanRatio = q11EdgeS000G038082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082F03AtanRatio q11EdgeS000G038082F03AtanDown q11EdgeS000G038082F03AtanUp q11EdgeS000G038082F03AtanH0 q11EdgeS000G038082F03AtanP6 q11EdgeS000G038082F03AtanSeries
    q11EdgeS000G038082F03AtanDown_exact q11EdgeS000G038082F03AtanUp_exact q11EdgeS000G038082F03AtanH0_exact q11EdgeS000G038082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03AtanDown = N3.frac (786601075) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G038082F03AtanUp = N3.frac (12585617201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082F03AtanH0 = N3.frac (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_677046be98c58114
  have hBridge7 : q11EdgeS000G038082F03AtanP6 = N3.frac (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_74e8b3380ed56c38
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (786601075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 786601075 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (786601075 : Int) * (1627468933423039122392645908421151530143289379318546256987987849435048519400587890399249058875076148064025913993 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (1280168812559666003441111843658429346348606329808051253183977504452547308037660790220031488903873188774021952774751342475 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanH0) = N3.frac (1280168812559666003441111843658429346348606329808051253183977504452547308037660790220031488903873188774021952774751342475) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (786601075 : Int) * (56111829276967000502989958151144797222977577729616673729979380002689820394519171879479432165622711181640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (44137625229478715335177441795895509976251177343012534893926040037949315613885704708508291781868402659893035888671875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) = N3.frac (44137625229478715335177441795895509976251177343012534893926040037949315613885704708508291781868402659893035888671875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44137625229478715335177441795895509976251177343012534893926040037949315613885704708508291781868402659893035888671875 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3395201940729131948859803215068885382788552103308656530302003079842255047221977285269868598605261743068695068359375 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) / (13 : Rat)) = N3.frac (3395201940729131948859803215068885382788552103308656530302003079842255047221977285269868598605261743068695068359375) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((1280168812559666003441111843658429346348606329808051253183977504452547308037660790220031488903873188774021952774751342475 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (3395201940729131948859803215068885382788552103308656530302003079842255047221977285269868598605261743068695068359375 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanH0) - ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) / (13 : Rat))) = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((1280168812559666003441111843658429346348606329808051253183977504452547308037660790220031488903873188774021952774751342475 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (3395201940729131948859803215068885382788552103308656530302003079842255047221977285269868598605261743068695068359375 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (6045426292846800040330610894493667907880439510479258123509382405671823477158246303898805495193812902502816486188080738409024720935616629584475 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanH0) + ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) / (13 : Rat))) = N3.frac (6045426292846800040330610894493667907880439510479258123509382405671823477158246303898805495193812902502816486188080738409024720935616629584475) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12585617201 : Int) * 68719476736 - (786601075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G038082F03AtanUp - q11EdgeS000G038082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((6045426292846800040330610894493667907880439510479258123509382405671823477158246303898805495193812902502816486188080738409024720935616629584475 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 468 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * ((693 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanH0) + ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F03AtanUp - q11EdgeS000G038082F03AtanDown)) = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082F03AtanSeries.lo = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a91aa05a92788c33
  have hBridge52 : q11EdgeS000G038082F03AtanSeries.hi = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_48f9fc708b8b2c92
  have hInt53 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanH0) - ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) / (13 : Rat))) = q11EdgeS000G038082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanH0) + ((q11EdgeS000G038082F03AtanDown * q11EdgeS000G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F03AtanUp - q11EdgeS000G038082F03AtanDown)) = q11EdgeS000G038082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_243d556e943532e5 : q11EdgeS000G038082F03AtanShifted.lo = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e806a4d4559baedc : q11EdgeS000G038082F03AtanShifted.hi = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanShifted_exact : atanS q11EdgeS000G038082F03AtanReduced = q11EdgeS000G038082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082F03AtanReduced q11EdgeS000G038082F03AtanRatio q11EdgeS000G038082F03AtanIndex q11EdgeS000G038082F03AtanSeries q11EdgeS000G038082F03AtanShifted
    q11EdgeS000G038082F03AtanIndex_exact q11EdgeS000G038082F03AtanRatio_exact q11EdgeS000G038082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03AtanSeries.lo = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a91aa05a92788c33
  have hBridge5 : q11EdgeS000G038082F03AtanSeries.hi = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_48f9fc708b8b2c92
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 468 : Nat) : Int) + (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * 1) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * 1 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082F03AtanSeries.lo) = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 468 : Nat) : Int) + (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * 1) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * 1 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082F03AtanSeries.hi) = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082F03AtanShifted.lo = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_243d556e943532e5
  have hBridge17 : q11EdgeS000G038082F03AtanShifted.hi = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e806a4d4559baedc
  have hInt18 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082F03AtanSeries.lo) = q11EdgeS000G038082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082F03AtanSeries.hi) = q11EdgeS000G038082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5948897c1166ee72 : q11EdgeS000G038082F03AtanPositive.lo = N3.frac (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77c8fe62f591c0d1 : q11EdgeS000G038082F03AtanPositive.hi = N3.frac (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F03AtanPositive_exact : atanP q11EdgeS000G038082F03AtanMagnitude = q11EdgeS000G038082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082F03AtanMagnitude q11EdgeS000G038082F03AtanReduced q11EdgeS000G038082F03AtanShifted q11EdgeS000G038082F03AtanPositive
    q11EdgeS000G038082F03AtanReduced_exact q11EdgeS000G038082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03AtanMagnitude = N3.frac (1846663319480447030709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (1846663319480447030709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1825525391467947030708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082F03AtanShifted.lo = N3.frac (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_243d556e943532e5
  have hBridge24 : q11EdgeS000G038082F03AtanShifted.hi = N3.frac (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e806a4d4559baedc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 468 : Nat) : Int) - (6045426293327165064837042068915628165283228762099620846818242627320109064499729445476130134385488468360358668093453765708087889754986402427483 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309 : Int) * 100000000000000000000 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F03AtanShifted.hi) = N3.frac (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 468 : Nat) : Int) - (6045426292846800040330606188743778057303558390792002038034241860738608291360295305322536833828317452842299102150203071516248827724251883490725 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363 : Int) * 200000000000000000000 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F03AtanShifted.lo) = N3.frac (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082F03AtanPositive.lo = N3.frac (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5948897c1166ee72
  have hBridge46 : q11EdgeS000G038082F03AtanPositive.hi = N3.frac (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_77c8fe62f591c0d1
  have hInt47 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F03AtanShifted.hi) = q11EdgeS000G038082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F03AtanShifted.lo) = q11EdgeS000G038082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082F03AtanValue_exact : atanI q11EdgeS000G038082F03AtanArgument = q11EdgeS000G038082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082F03AtanArgument q11EdgeS000G038082F03AtanMagnitude q11EdgeS000G038082F03AtanPositive q11EdgeS000G038082F03AtanValue
    q11EdgeS000G038082F03AtanMagnitude_exact q11EdgeS000G038082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03AtanArgument = N3.frac (1846663319480447030709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (1846663319480447030709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846663319480447030709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F03AtanPositive.lo = N3.frac (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5948897c1166ee72
  have hBridge10 : q11EdgeS000G038082F03AtanPositive.hi = N3.frac (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_77c8fe62f591c0d1
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1714523758605 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) ≤ (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19421284245224470466450226309710803782115330427583609906049966512867482137724562776646729613325911994057596070544507011685226291889748636992909192776892022784 rfl
  have hInt13 : (78544354183133557125515613362578894492659466124999147431101153846753251477089036429253480076791964917220036114167335782714383168303964704106430335578800540309 : Int) * 1099511627776 < ((1714523758605 : Int)+1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30948639348461087048617913576927910448592015868047531671457304290350820528533913309858310201137903099303246676769739119108721600973247023807090807223107977215 rfl
  have hBridge14 : (rdn q11EdgeS000G038082F03AtanPositive.lo) = N3.frac (1714523758605) 1099511627776 := root129_rdn_cert (1714523758605 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1714523758607 : Int)-1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) < (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19421284522136547307319651198034374149406778121025356757392672145005367712644486282913794842800212208691749124281732609878479369207565871648497252586055794687 rfl
  have hInt17 : (78544354183179368304404627657229970949284992063395241050394644264619566056926668354802163724652101274199617469964894678107624670518503627987858838165674112363 : Int) * 1099511627776 ≤ (1714523758607 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30948639071549010207748488688604340081300568174605784820114598658212934953613989803591244971663602884669093623032513520915468523655429789151502747413944205312 rfl
  have hBridge18 : (rup q11EdgeS000G038082F03AtanPositive.hi) = N3.frac (1714523758607) 1099511627776 := root129_rup_cert (1714523758607 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082F03AtanValue.lo = N3.frac (1714523758605) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G038082F03AtanValue.hi = N3.frac (1714523758607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714523758605 : Int) * 1099511627776 = (1714523758605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082F03AtanPositive.lo) = q11EdgeS000G038082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714523758607 : Int) * 1099511627776 = (1714523758607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082F03AtanPositive.hi) = q11EdgeS000G038082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082F03 : EV := ⟨⟨((643955886937 : Rat) / 137438953472), ((5151647095503 : Rat) / 1099511627776)⟩, ⟨((3904859736037 : Rat) / 2199023255552), ((3904859736039 : Rat) / 2199023255552)⟩, ⟨((1714523758605 : Rat) / 1099511627776), ((1714523758607 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G038082F03AtU_exact : edge q11EdgeS000G038082F03U q11EdgeS000G038082Y = q11EdgeS000G038082F03 := by
  refine q11Edge082_exact q11EdgeS000G038082F03U q11EdgeS000G038082Y q11EdgeS000G038082F03LogArgument q11EdgeS000G038082F03AtanArgument q11EdgeS000G038082F03LogValue q11EdgeS000G038082F03AtanValue q11EdgeS000G038082F03
    q11EdgeS000G038082F03LogArgument_exact q11EdgeS000G038082F03AtanArgument_exact q11EdgeS000G038082F03LogValue_exact q11EdgeS000G038082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F03U = N3.frac (1846663319480447030709) (312772648958280205000) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (312772648958280205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312772648958280204999 rfl
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (1846663319480447030709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846663319480447030709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082F03LogValue.lo = N3.frac (3904859736037) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082F03LogValue.hi = N3.frac (3904859736039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904859736037 : Int) * (2199023255552 : Int) = (3904859736037 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) = N3.frac (3904859736037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904859736039 : Int) * (2199023255552 : Int) = (3904859736039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) = N3.frac (3904859736039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082F03AtanValue.lo = N3.frac (1714523758605) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G038082F03AtanValue.hi = N3.frac (1714523758607) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904859736037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705836480485 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705836480485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1846663319480447030709 : Int) * (1705836480485 : Int) * (137558865751972039565227589632000 : Int) = (630021131508654580327821854842773 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) - (1 : Rat))) = N3.frac (630021131508654580327821854842773) (137558865751972039565227589632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (1714523758605 : Int) * (2149357277374563118206681088 : Int) = (226509248656958858891015625 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.lo) = N3.frac (226509248656958858891015625) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((630021131508654580327821854842773 : Int) * 2149357277374563118206681088 + (226509248656958858891015625 : Int) * 137558865751972039565227589632000) * (137558865751972039565227589632000 : Int) = (644517723422699947296846854842773 : Int) * 137558865751972039565227589632000 * 2149357277374563118206681088 := rfl
  have hBridge57 : ((q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.lo)) = N3.frac (644517723422699947296846854842773) (137558865751972039565227589632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904859736039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705836480487 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705836480487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11275316864915740947969474560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1846663319480447030709 : Int) * (1705836480487 : Int) * (11275316864915740947969474560000 : Int) = (51641076353228954561935576529103 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) - (1 : Rat))) = N3.frac (51641076353228954561935576529103) (11275316864915740947969474560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (1714523758607 : Int) * (2149357277374563118206681088 : Int) = (226509248657223082991171875 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.hi) = N3.frac (226509248657223082991171875) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11275316864915740947969474560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51641076353228954561935576529103 : Int) * 2149357277374563118206681088 + (226509248657223082991171875 : Int) * 11275316864915740947969474560000) * (687794328759860197826137948160000 : Int) = (3222588617117277614835245168275283 : Int) * 11275316864915740947969474560000 * 2149357277374563118206681088 := rfl
  have hBridge77 : ((q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.hi)) = N3.frac (3222588617117277614835245168275283) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137558865751972039565227589632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5151647095496 : Int) * 137558865751972039565227589632000 ≤ (644517723422699947296846854842773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103635600777589674465526282190848 rfl
  have hInt80 : (644517723422699947296846854842773 : Int) * 1099511627776 < ((5151647095496 : Int)+1) * 137558865751972039565227589632000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33923264974382365099701307441151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.lo))) = N3.frac (5151647095496) 1099511627776 := root129_rdn_cert (5151647095496 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5151647095503 : Int)-1) * 687794328759860197826137948160000 < (3222588617117277614835245168275283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545233206588486009949600620740607 rfl
  have hInt84 : (3222588617117277614835245168275283 : Int) * 1099511627776 ≤ (5151647095503 : Int) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142561122171374187876537327419392 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.hi))) = N3.frac (5151647095503) 1099511627776 := root129_rup_cert (5151647095503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082F03.g.lo = N3.frac (643955886937) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5151647095496 : Int) * 137438953472 = (643955886937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.lo))) = q11EdgeS000G038082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082F03.g.hi = N3.frac (5151647095503) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5151647095503 : Int) * 1099511627776 = (5151647095503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F03AtanValue.hi))) = q11EdgeS000G038082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082F03.l.lo = N3.frac (3904859736037) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904859736037 : Int) * 2199023255552 = (3904859736037 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.lo) = q11EdgeS000G038082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082F03.l.hi = N3.frac (3904859736039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904859736039 : Int) * 2199023255552 = (3904859736039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F03LogValue.hi) = q11EdgeS000G038082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082F03.a.lo = N3.frac (1714523758605) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714523758605 : Int) * 1099511627776 = (1714523758605 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G038082F03AtanValue.lo = q11EdgeS000G038082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082F03.a.hi = N3.frac (1714523758607) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714523758607 : Int) * 1099511627776 = (1714523758607 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G038082F03AtanValue.hi = q11EdgeS000G038082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082F03_exact : edge (q11EdgeS000G038082X + frequencyEdge 3) q11EdgeS000G038082Y = q11EdgeS000G038082F03 := by
  rw [q11EdgeS000G038082F03U_exact]
  exact q11EdgeS000G038082F03AtU_exact

end Li2Lean.P0.Q11Data
end
