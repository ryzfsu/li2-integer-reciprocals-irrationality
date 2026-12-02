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
def q11EdgeS000G038082F00U : Rat := ((908345372605606415709 : Rat) / 312772648958280205000)
def q11EdgeS000G038082F00LogArgument : Rat := ((825538127934679586492471878243902121972681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082F00AtanArgument : Rat := ((908345372605606415709 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082F00U_exact : q11EdgeS000G038082X + frequencyEdge 0 = q11EdgeS000G038082F00U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 2 + (1 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (908345372605606415709 : Int) * 312772648958280205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G038082X + frequencyEdge 0) = N3.frac (908345372605606415709) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082F00U = N3.frac (908345372605606415709) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908345372605606415709 : Int) * 312772648958280205000 = (908345372605606415709 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X + frequencyEdge 0) = q11EdgeS000G038082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082F00LogArgument_exact : q11EdgeS000G038082F00U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082F00LogArgument := by
  have hBridge1 : q11EdgeS000G038082F00U = N3.frac (908345372605606415709) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908345372605606415709 : Int) * (908345372605606415709 : Int) * (97826729936379579405966631294842025000000 : Int) = (825091315934017954292315628243902121972681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082F00U * q11EdgeS000G038082F00U) = N3.frac (825091315934017954292315628243902121972681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00U ^ 2) = (q11EdgeS000G038082F00U * q11EdgeS000G038082F00U) := pow_two q11EdgeS000G038082F00U
  have hBridge8 : (q11EdgeS000G038082F00U ^ 2) = N3.frac (825091315934017954292315628243902121972681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((825091315934017954292315628243902121972681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (825538127934679586492471878243902121972681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082F00U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (825538127934679586492471878243902121972681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082F00LogArgument = N3.frac (825538127934679586492471878243902121972681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825538127934679586492471878243902121972681 : Int) * 97826729936379579405966631294842025000000 = (825538127934679586492471878243902121972681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082F00U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082F00AtanArgument_exact : q11EdgeS000G038082F00U / q11EdgeS000G038082Y = q11EdgeS000G038082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G038082F00U = N3.frac (908345372605606415709) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908345372605606415709 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (908345372605606415709 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082F00U / q11EdgeS000G038082Y) = N3.frac (908345372605606415709) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082F00AtanArgument = N3.frac (908345372605606415709) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908345372605606415709 : Int) * 21137928012500000000 = (908345372605606415709 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082F00U / q11EdgeS000G038082Y) = q11EdgeS000G038082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082F00LogK : Int := 3
def q11EdgeS000G038082F00LogDown : Rat := ((289954229351 : Rat) / 274877906944)
def q11EdgeS000G038082F00LogUp : Rat := ((1159816917405 : Rat) / 1099511627776)
def q11EdgeS000G038082F00LogY : Rat := ((15076322407 : Rat) / 564832136295)
theorem q11EdgeS000G038082F00LogK_exact : logRed q11EdgeS000G038082F00LogArgument = q11EdgeS000G038082F00LogK := by
  have hBridge1 : q11EdgeS000G038082F00LogArgument = N3.frac (825538127934679586492471878243902121972681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21529893212038280569686627272800563537721 : Int) * 825538127934679586492471878243902121972681 + (-181686004923793197705330120774797414627787 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082F00LogArgument.num = (825538127934679586492471878243902121972681 : Int) ∧ q11EdgeS000G038082F00LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (21529893212038280569686627272800563537721) (-181686004923793197705330120774797414627787) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825538127934679586492471878243902121972681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825538127934679586492471878243902121972681 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825538127934679586492471878243902121972681 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782613839491036635247733050358736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825538127934679586492471878243902121972681 : Int) * 1 * (782613839491036635247733050358736200000000 : Int) = (825538127934679586492471878243902121972681 : Int) * 97826729936379579405966631294842025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082F00LogArgument / pow2z (3 : Int)) = N3.frac (825538127934679586492471878243902121972681) (782613839491036635247733050358736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782613839491036635247733050358736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782613839491036635247733050358736199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825538127934679586492471878243902121972681 : Int) * 3 ≤ (4 : Int) * 782613839491036635247733050358736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653840974160107781513516566703238434081957 rfl
  have hBridge42 : (q11EdgeS000G038082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782613839491036635247733050358736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782613839491036635247733050358736199999999 rfl
  have hInt45 : (2 : Int) * 782613839491036635247733050358736200000000 ≤ (825538127934679586492471878243902121972681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911386704821965488981949534014233965918043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G038082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825538127934679586492471878243902121972681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G038082F00LogDown_exact : rdn (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK) = q11EdgeS000G038082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogArgument = N3.frac (825538127934679586492471878243902121972681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782613839491036635247733050358736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825538127934679586492471878243902121972681 : Int) * 1 * (782613839491036635247733050358736200000000 : Int) = (825538127934679586492471878243902121972681 : Int) * 97826729936379579405966631294842025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK) = N3.frac (825538127934679586492471878243902121972681) (782613839491036635247733050358736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782613839491036635247733050358736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159816917404 : Int) * 782613839491036635247733050358736200000000 ≤ (825538127934679586492471878243902121972681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408338563878258871697586630978157712787456 rfl
  have hInt18 : (825538127934679586492471878243902121972681 : Int) * 1099511627776 < ((1159816917404 : Int)+1) * 782613839491036635247733050358736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374275275612777763550146419380578487212543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK)) = N3.frac (1159816917404) 1099511627776 := root129_rdn_cert (1159816917404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F00LogDown = N3.frac (289954229351) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159816917404 : Int) * 274877906944 = (289954229351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK)) = q11EdgeS000G038082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F00LogUp_exact : rup (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK) = q11EdgeS000G038082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogArgument = N3.frac (825538127934679586492471878243902121972681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782613839491036635247733050358736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825538127934679586492471878243902121972681 : Int) * 1 * (782613839491036635247733050358736200000000 : Int) = (825538127934679586492471878243902121972681 : Int) * 97826729936379579405966631294842025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK) = N3.frac (825538127934679586492471878243902121972681) (782613839491036635247733050358736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782613839491036635247733050358736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159816917405 : Int)-1) * 782613839491036635247733050358736200000000 < (825538127934679586492471878243902121972681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408338563878258871697586630978157712787455 rfl
  have hInt18 : (825538127934679586492471878243902121972681 : Int) * 1099511627776 ≤ (1159816917405 : Int) * 782613839491036635247733050358736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374275275612777763550146419380578487212544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK)) = N3.frac (1159816917405) 1099511627776 := root129_rup_cert (1159816917405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F00LogUp = N3.frac (1159816917405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159816917405 : Int) * 1099511627776 = (1159816917405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082F00LogArgument / pow2z q11EdgeS000G038082F00LogK)) = q11EdgeS000G038082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F00LogY_exact : logCoordinate q11EdgeS000G038082F00LogDown = q11EdgeS000G038082F00LogY := by
  have hBridge1 : q11EdgeS000G038082F00LogDown = N3.frac (289954229351) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289954229351 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15076322407 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082F00LogDown - (1 : Rat)) = N3.frac (15076322407) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289954229351 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (564832136295 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082F00LogDown + (1 : Rat)) = N3.frac (564832136295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15076322407 : Int) * 274877906944 * (564832136295 : Int) = (15076322407 : Int) * 274877906944 * (564832136295 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082F00LogDown - (1 : Rat)) / (q11EdgeS000G038082F00LogDown + (1 : Rat))) = N3.frac (15076322407) (564832136295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082F00LogDown = ((q11EdgeS000G038082F00LogDown - (1 : Rat)) / (q11EdgeS000G038082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082F00LogDown = N3.frac (15076322407) (564832136295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt23 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15076322407 : Int) * 564832136295 = (15076322407 : Int) * 564832136295 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082F00LogDown = q11EdgeS000G038082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082F00LogH0 : Rat := ((36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724 : Rat) / 36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875)
def q11EdgeS000G038082F00LogH1 : Rat := ((38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801 : Rat) / 113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875)
def q11EdgeS000G038082F00LogH2 : Rat := ((71475984111054285683122508977484552916350919345011682560910891874683424 : Rat) / 357198045222422116323759296941725676078821044152738964195891166169546875)
def q11EdgeS000G038082F00LogH3 : Rat := ((160034259361864164387369146217298152174906039601 : Rat) / 1119619045240238073866822944646008105041198856875)
def q11EdgeS000G038082F00LogH4 : Rat := ((390159380398131812451124 : Rat) / 3509388764107308019597275)
def q11EdgeS000G038082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F00LogP1 : Rat := ((227295497319810273649 : Rat) / 319035342191573456327025)
def q11EdgeS000G038082F00LogP2 : Rat := ((51663243101859879291789528237448263775201 : Rat) / 101783549567294370351529358604182555003745350625)
def q11EdgeS000G038082F00LogP3 : Rat := ((11742822533991498801987928417287654471102349457323965629978449 : Rat) / 32472549565674737847614481540156879643529185832067178563262833288140625)
def q11EdgeS000G038082F00LogP4 : Rat := ((2669090687801872401980215613711235867300868896522731800510473760113431452662590401 : Rat) / 10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625)
def q11EdgeS000G038082F00LogP5 : Rat := ((606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249 : Rat) / 3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625)
def q11EdgeS000G038082F00LogP6 : Rat := ((137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601 : Rat) / 1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625)
theorem q11EdgeS000G038082F00LogH6_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 6 0 = q11EdgeS000G038082F00LogH6 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082F00LogH5_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 5 1 = q11EdgeS000G038082F00LogH5 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227295497319810273649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 319035342191573456327025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH6)) = q11EdgeS000G038082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 5 0 q11EdgeS000G038082F00LogH6 q11EdgeS000G038082F00LogH5 q11EdgeS000G038082F00LogH6_exact hBridge32
theorem q11EdgeS000G038082F00LogH4_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 4 2 = q11EdgeS000G038082F00LogH4 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH4 = N3.frac (390159380398131812451124) (3509388764107308019597275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3509388764107308019597275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227295497319810273649 : Int) * (1 : Int) * (3509388764107308019597275 : Int) = (227295497319810273649 : Int) * 319035342191573456327025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH5) = N3.frac (227295497319810273649) (3509388764107308019597275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3509388764107308019597275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3509388764107308019597275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3509388764107308019597275 + (227295497319810273649 : Int) * 9) * (3509388764107308019597275 : Int) = (390159380398131812451124 : Int) * 9 * 3509388764107308019597275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH5)) = N3.frac (390159380398131812451124) (3509388764107308019597275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3509388764107308019597275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3509388764107308019597275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (390159380398131812451124 : Int) * 3509388764107308019597275 = (390159380398131812451124 : Int) * 3509388764107308019597275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH5)) = q11EdgeS000G038082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 4 1 q11EdgeS000G038082F00LogH5 q11EdgeS000G038082F00LogH4 q11EdgeS000G038082F00LogH5_exact hBridge32
theorem q11EdgeS000G038082F00LogH3_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 3 3 = q11EdgeS000G038082F00LogH3 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH3 = N3.frac (160034259361864164387369146217298152174906039601) (1119619045240238073866822944646008105041198856875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F00LogH4 = N3.frac (390159380398131812451124) (3509388764107308019597275) := rfl
  have hInt19 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3509388764107308019597275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119619045240238073866822944646008105041198856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227295497319810273649 : Int) * (390159380398131812451124 : Int) * (1119619045240238073866822944646008105041198856875 : Int) = (88681470401582406394439839296994311877631476 : Int) * 319035342191573456327025 * 3509388764107308019597275 := rfl
  have hBridge23 : ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH4) = N3.frac (88681470401582406394439839296994311877631476) (1119619045240238073866822944646008105041198856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119619045240238073866822944646008105041198856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1119619045240238073866822944646008105041198856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1119619045240238073866822944646008105041198856875 + (88681470401582406394439839296994311877631476 : Int) * 7) * (1119619045240238073866822944646008105041198856875 : Int) = (160034259361864164387369146217298152174906039601 : Int) * 7 * 1119619045240238073866822944646008105041198856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH4)) = N3.frac (160034259361864164387369146217298152174906039601) (1119619045240238073866822944646008105041198856875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1119619045240238073866822944646008105041198856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1119619045240238073866822944646008105041198856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160034259361864164387369146217298152174906039601 : Int) * 1119619045240238073866822944646008105041198856875 = (160034259361864164387369146217298152174906039601 : Int) * 1119619045240238073866822944646008105041198856875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH4)) = q11EdgeS000G038082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 3 2 q11EdgeS000G038082F00LogH4 q11EdgeS000G038082F00LogH3 q11EdgeS000G038082F00LogH4_exact hBridge32
theorem q11EdgeS000G038082F00LogH2_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 2 4 = q11EdgeS000G038082F00LogH2 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH2 = N3.frac (71475984111054285683122508977484552916350919345011682560910891874683424) (357198045222422116323759296941725676078821044152738964195891166169546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F00LogH3 = N3.frac (160034259361864164387369146217298152174906039601) (1119619045240238073866822944646008105041198856875) := rfl
  have hInt19 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1119619045240238073866822944646008105041198856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227295497319810273649 : Int) * (160034259361864164387369146217298152174906039601 : Int) * (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) = (36375066569862418370649589139417700586710514463889721732658640774049 : Int) * 319035342191573456327025 * 1119619045240238073866822944646008105041198856875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH3) = N3.frac (36375066569862418370649589139417700586710514463889721732658640774049) (357198045222422116323759296941725676078821044152738964195891166169546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357198045222422116323759296941725676078821044152738964195891166169546875 + (36375066569862418370649589139417700586710514463889721732658640774049 : Int) * 5) * (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) = (71475984111054285683122508977484552916350919345011682560910891874683424 : Int) * 5 * 357198045222422116323759296941725676078821044152738964195891166169546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH3)) = N3.frac (71475984111054285683122508977484552916350919345011682560910891874683424) (357198045222422116323759296941725676078821044152738964195891166169546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71475984111054285683122508977484552916350919345011682560910891874683424 : Int) * 357198045222422116323759296941725676078821044152738964195891166169546875 = (71475984111054285683122508977484552916350919345011682560910891874683424 : Int) * 357198045222422116323759296941725676078821044152738964195891166169546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH3)) = q11EdgeS000G038082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 2 3 q11EdgeS000G038082F00LogH3 q11EdgeS000G038082F00LogH2 q11EdgeS000G038082F00LogH3_exact hBridge32
theorem q11EdgeS000G038082F00LogH1_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 1 5 = q11EdgeS000G038082F00LogH1 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH1 = N3.frac (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801) (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F00LogH2 = N3.frac (71475984111054285683122508977484552916350919345011682560910891874683424) (357198045222422116323759296941725676078821044152738964195891166169546875) := rfl
  have hInt19 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357198045222422116323759296941725676078821044152738964195891166169546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227295497319810273649 : Int) * (71475984111054285683122508977484552916350919345011682560910891874683424 : Int) * (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) = (16246169354944941096213162300137945761825575686779953380729387984276264016888884444684294176 : Int) * 319035342191573456327025 * 357198045222422116323759296941725676078821044152738964195891166169546875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH2) = N3.frac (16246169354944941096213162300137945761825575686779953380729387984276264016888884444684294176) (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 + (16246169354944941096213162300137945761825575686779953380729387984276264016888884444684294176 : Int) * 3) * (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) = (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801 : Int) * 3 * 113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH2)) = N3.frac (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801) (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801 : Int) * 113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 = (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801 : Int) * 113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH2)) = q11EdgeS000G038082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 1 4 q11EdgeS000G038082F00LogH2 q11EdgeS000G038082F00LogH1 q11EdgeS000G038082F00LogH2_exact hBridge32
theorem q11EdgeS000G038082F00LogH0_exact : hsum (q11EdgeS000G038082F00LogY ^ 2) 0 6 = q11EdgeS000G038082F00LogH0 := by
  have hBridge1 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt2 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge6 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge8 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F00LogH0 = N3.frac (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724) (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F00LogH1 = N3.frac (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801) (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875) := rfl
  have hInt19 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (227295497319810273649 : Int) * (38002513031920468296506451255407531664435789985950210197549776186183212503946200689226706559801 : Int) * (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) = (8637800098992933798015350839714085893896932402063018480702775149044742090543022910656479747978593947185981192983849 : Int) * 319035342191573456327025 * 113958800587696570066230714279322181156021893230790290732507140394596808719787935414346066796875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH1) = N3.frac (8637800098992933798015350839714085893896932402063018480702775149044742090543022910656479747978593947185981192983849) (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 + (8637800098992933798015350839714085893896932402063018480702775149044742090543022910656479747978593947185981192983849 : Int) * 1) * (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) = (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724 : Int) * 1 * 36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH1)) = N3.frac (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724) (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724 : Int) * 36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 = (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724 : Int) * 36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F00LogY ^ 2) * q11EdgeS000G038082F00LogH1)) = q11EdgeS000G038082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 0 5 q11EdgeS000G038082F00LogH1 q11EdgeS000G038082F00LogH0 q11EdgeS000G038082F00LogH1_exact hBridge32
theorem q11EdgeS000G038082F00LogP0_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F00LogP0 := by
  have hBridge1 : q11EdgeS000G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082F00LogP1_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F00LogP1 := by
  have hBridge1 : q11EdgeS000G038082F00LogP1 = N3.frac (227295497319810273649) (319035342191573456327025) := rfl
  have hBridge2 : q11EdgeS000G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt4 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge8 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge10 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (227295497319810273649 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 1 * 319035342191573456327025 := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogP0 * (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227295497319810273649 : Int) * 319035342191573456327025 = (227295497319810273649 : Int) * 319035342191573456327025 := rfl
  have hBridge19 : (q11EdgeS000G038082F00LogP0 * (q11EdgeS000G038082F00LogY ^ 2)) = q11EdgeS000G038082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 0 q11EdgeS000G038082F00LogP0 q11EdgeS000G038082F00LogP1 q11EdgeS000G038082F00LogP0_exact hBridge19
theorem q11EdgeS000G038082F00LogP2_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F00LogP2 := by
  have hBridge1 : q11EdgeS000G038082F00LogP2 = N3.frac (51663243101859879291789528237448263775201) (101783549567294370351529358604182555003745350625) := rfl
  have hBridge2 : q11EdgeS000G038082F00LogP1 = N3.frac (227295497319810273649) (319035342191573456327025) := rfl
  have hBridge3 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt4 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge8 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge10 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge9.trans hBridge8
  have hInt11 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101783549567294370351529358604182555003745350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227295497319810273649 : Int) * (227295497319810273649 : Int) * (101783549567294370351529358604182555003745350625 : Int) = (51663243101859879291789528237448263775201 : Int) * 319035342191573456327025 * 319035342191573456327025 := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogP1 * (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (51663243101859879291789528237448263775201) (101783549567294370351529358604182555003745350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101783549567294370351529358604182555003745350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101783549567294370351529358604182555003745350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51663243101859879291789528237448263775201 : Int) * 101783549567294370351529358604182555003745350625 = (51663243101859879291789528237448263775201 : Int) * 101783549567294370351529358604182555003745350625 := rfl
  have hBridge19 : (q11EdgeS000G038082F00LogP1 * (q11EdgeS000G038082F00LogY ^ 2)) = q11EdgeS000G038082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 1 q11EdgeS000G038082F00LogP1 q11EdgeS000G038082F00LogP2 q11EdgeS000G038082F00LogP1_exact hBridge19
theorem q11EdgeS000G038082F00LogP3_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F00LogP3 := by
  have hBridge1 : q11EdgeS000G038082F00LogP3 = N3.frac (11742822533991498801987928417287654471102349457323965629978449) (32472549565674737847614481540156879643529185832067178563262833288140625) := rfl
  have hBridge2 : q11EdgeS000G038082F00LogP2 = N3.frac (51663243101859879291789528237448263775201) (101783549567294370351529358604182555003745350625) := rfl
  have hBridge3 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt4 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge8 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge10 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge9.trans hBridge8
  have hInt11 : (101783549567294370351529358604182555003745350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32472549565674737847614481540156879643529185832067178563262833288140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51663243101859879291789528237448263775201 : Int) * (227295497319810273649 : Int) * (32472549565674737847614481540156879643529185832067178563262833288140625 : Int) = (11742822533991498801987928417287654471102349457323965629978449 : Int) * 101783549567294370351529358604182555003745350625 * 319035342191573456327025 := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogP2 * (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (11742822533991498801987928417287654471102349457323965629978449) (32472549565674737847614481540156879643529185832067178563262833288140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32472549565674737847614481540156879643529185832067178563262833288140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32472549565674737847614481540156879643529185832067178563262833288140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11742822533991498801987928417287654471102349457323965629978449 : Int) * 32472549565674737847614481540156879643529185832067178563262833288140625 = (11742822533991498801987928417287654471102349457323965629978449 : Int) * 32472549565674737847614481540156879643529185832067178563262833288140625 := rfl
  have hBridge19 : (q11EdgeS000G038082F00LogP2 * (q11EdgeS000G038082F00LogY ^ 2)) = q11EdgeS000G038082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 2 q11EdgeS000G038082F00LogP2 q11EdgeS000G038082F00LogP3 q11EdgeS000G038082F00LogP2_exact hBridge19
theorem q11EdgeS000G038082F00LogP4_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F00LogP4 := by
  have hBridge1 : q11EdgeS000G038082F00LogP4 = N3.frac (2669090687801872401980215613711235867300868896522731800510473760113431452662590401) (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625) := rfl
  have hBridge2 : q11EdgeS000G038082F00LogP3 = N3.frac (11742822533991498801987928417287654471102349457323965629978449) (32472549565674737847614481540156879643529185832067178563262833288140625) := rfl
  have hBridge3 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt4 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge8 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge10 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge9.trans hBridge8
  have hInt11 : (32472549565674737847614481540156879643529185832067178563262833288140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11742822533991498801987928417287654471102349457323965629978449 : Int) * (227295497319810273649 : Int) * (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 : Int) = (2669090687801872401980215613711235867300868896522731800510473760113431452662590401 : Int) * 32472549565674737847614481540156879643529185832067178563262833288140625 * 319035342191573456327025 := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogP3 * (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (2669090687801872401980215613711235867300868896522731800510473760113431452662590401) (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2669090687801872401980215613711235867300868896522731800510473760113431452662590401 : Int) * 10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 = (2669090687801872401980215613711235867300868896522731800510473760113431452662590401 : Int) * 10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 := rfl
  have hBridge19 : (q11EdgeS000G038082F00LogP3 * (q11EdgeS000G038082F00LogY ^ 2)) = q11EdgeS000G038082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 3 q11EdgeS000G038082F00LogP3 q11EdgeS000G038082F00LogP4 q11EdgeS000G038082F00LogP3_exact hBridge19
theorem q11EdgeS000G038082F00LogP5_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F00LogP5 := by
  have hBridge1 : q11EdgeS000G038082F00LogP5 = N3.frac (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249) (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625) := rfl
  have hBridge2 : q11EdgeS000G038082F00LogP4 = N3.frac (2669090687801872401980215613711235867300868896522731800510473760113431452662590401) (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625) := rfl
  have hBridge3 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt4 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge8 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge10 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge9.trans hBridge8
  have hInt11 : (10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2669090687801872401980215613711235867300868896522731800510473760113431452662590401 : Int) * (227295497319810273649 : Int) * (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 : Int) = (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249 : Int) * 10359890962517870006020974025392925559638353930071844612046103672236073519980721401304187890625 * 319035342191573456327025 := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogP4 * (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249) (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249 : Int) * 3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 = (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249 : Int) * 3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 := rfl
  have hBridge19 : (q11EdgeS000G038082F00LogP4 * (q11EdgeS000G038082F00LogY ^ 2)) = q11EdgeS000G038082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 4 q11EdgeS000G038082F00LogP4 q11EdgeS000G038082F00LogP5 q11EdgeS000G038082F00LogP4_exact hBridge19
theorem q11EdgeS000G038082F00LogP6_exact : (q11EdgeS000G038082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F00LogP6 := by
  have hBridge1 : q11EdgeS000G038082F00LogP6 = N3.frac (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601) (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625) := rfl
  have hBridge2 : q11EdgeS000G038082F00LogP5 = N3.frac (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249) (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625) := rfl
  have hBridge3 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hInt4 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge8 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge10 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge9.trans hBridge8
  have hInt11 : (3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606672295275601048398591331257529055847389863554450629207140508680730269520885952659150922809010643249 : Int) * (227295497319810273649 : Int) * (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 : Int) = (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601 : Int) * 3305171358294277957343101668193933931549527180462290084050764299445687916263126191177594624810507066491883294931640625 * 319035342191573456327025 := rfl
  have hBridge15 : (q11EdgeS000G038082F00LogP5 * (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601) (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601 : Int) * 1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 = (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601 : Int) * 1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 := rfl
  have hBridge19 : (q11EdgeS000G038082F00LogP5 * (q11EdgeS000G038082F00LogY ^ 2)) = q11EdgeS000G038082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00LogY ^ 2) 5 q11EdgeS000G038082F00LogP5 q11EdgeS000G038082F00LogP6 q11EdgeS000G038082F00LogP5_exact hBridge19
def q11EdgeS000G038082F00LogPositive : QI := ⟨((2345079739211 : Rat) / 1099511627776), ((2345079739213 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F00LogPositive_exact : logPos q11EdgeS000G038082F00LogArgument q11EdgeS000G038082F00LogK = q11EdgeS000G038082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082F00LogArgument q11EdgeS000G038082F00LogK q11EdgeS000G038082F00LogDown q11EdgeS000G038082F00LogUp q11EdgeS000G038082F00LogY q11EdgeS000G038082F00LogH0 q11EdgeS000G038082F00LogP6 q11EdgeS000G038082F00LogPositive
    q11EdgeS000G038082F00LogDown_exact q11EdgeS000G038082F00LogUp_exact q11EdgeS000G038082F00LogY_exact q11EdgeS000G038082F00LogH0_exact q11EdgeS000G038082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00LogDown = N3.frac (289954229351) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G038082F00LogUp = N3.frac (1159816917405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082F00LogY = N3.frac (15076322407) (564832136295) := rfl
  have hBridge7 : q11EdgeS000G038082F00LogH0 = N3.frac (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724) (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875) := rfl
  have hBridge8 : q11EdgeS000G038082F00LogP6 = N3.frac (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601) (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289954229351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289954229350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (564832136295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564832136294 rfl
  have hInt15 : (0 : Int) * 564832136295 ≤ (15076322407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15076322407 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G038082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15076322407 : Int) * (36365522741336050464572133700972987332938695917487253943039110069051611820984931125864197352663556325357902225441030724 : Int) * (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) = (548258345347472762735911618983778886629310830418172509758339636811382132536181189942218135787031655360299923615931776961416632668 : Int) * 564832136295 * 36356884941237057530774118350133273247044798985085190924558407293902567078894388102953540872915577731410716244248046875 := rfl
  have hBridge21 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0) = N3.frac (548258345347472762735911618983778886629310830418172509758339636811382132536181189942218135787031655360299923615931776961416632668) (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (548258345347472762735911618983778886629310830418172509758339636811382132536181189942218135787031655360299923615931776961416632668 : Int) * (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) = (1096516690694945525471823237967557773258621660836345019516679273622764265072362379884436271574063310720599847231863553922833265336 : Int) * 1 * 20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) = N3.frac (1096516690694945525471823237967557773258621660836345019516679273622764265072362379884436271574063310720599847231863553922833265336) (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (595596551892448128500324486889583435978653060411072650241014259706468142570985057687630018633934910630082084759178736544310449460874087453976536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15076322407 : Int) * (137893881064818525036835771899376488616362809831493398173337345408015238919671131958612241238725826083111719333416204445601 : Int) * (595596551892448128500324486889583435978653060411072650241014259706468142570985057687630018633934910630082084759178736544310449460874087453976536865234375 : Int) = (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * 564832136295 * 1054466475295202605625540608812047047512713018500814036160425048901861265813204339833693064487739161863479793241530785596198562806269775390625 := rfl
  have hBridge31 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) = N3.frac (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607) (595596551892448128500324486889583435978653060411072650241014259706468142570985057687630018633934910630082084759178736544310449460874087453976536865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (564832136295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15076322407 : Int) * (15076322407 : Int) * (319035342191573456327025 : Int) = (227295497319810273649 : Int) * 564832136295 * 564832136295 := rfl
  have hBridge36 : (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) = N3.frac (227295497319810273649) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G038082F00LogY ^ 2) = (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogY) := pow_two q11EdgeS000G038082F00LogY
  have hBridge38 : (q11EdgeS000G038082F00LogY ^ 2) = N3.frac (227295497319810273649) (319035342191573456327025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 319035342191573456327025 - (227295497319810273649 : Int) * 1) * (319035342191573456327025 : Int) = (318808046694253646053376 : Int) * 1 * 319035342191573456327025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2)) = N3.frac (318808046694253646053376) (319035342191573456327025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (595596551892448128500324486889583435978653060411072650241014259706468142570985057687630018633934910630082084759178736544310449460874087453976536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (319035342191573456327025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595172221429451750717394522639158280763504135602087484499920190607268777624569000388869181719118302880562462764783403715616330841404904099020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318808046694253646053376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * 319035342191573456327025 * (595172221429451750717394522639158280763504135602087484499920190607268777624569000388869181719118302880562462764783403715616330841404904099020800000000000 : Int) = (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * 595596551892448128500324486889583435978653060411072650241014259706468142570985057687630018633934910630082084759178736544310449460874087453976536865234375 * (318808046694253646053376 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))) = N3.frac (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607) (595172221429451750717394522639158280763504135602087484499920190607268777624569000388869181719118302880562462764783403715616330841404904099020800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (595172221429451750717394522639158280763504135602087484499920190607268777624569000388869181719118302880562462764783403715616330841404904099020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * (297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 : Int) = (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * 1 * 595172221429451750717394522639158280763504135602087484499920190607268777624569000388869181719118302880562462764783403715616330841404904099020800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2)))) = N3.frac (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607) (297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G038082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G038082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G038082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G038082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159816917405 : Int) * 274877906944 - (289954229351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G038082F00LogUp - q11EdgeS000G038082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159816917404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289954229351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1159816917404 : Int) = (1 : Int) * 1099511627776 * (289954229351 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G038082F00LogUp - q11EdgeS000G038082F00LogDown) / q11EdgeS000G038082F00LogDown) = N3.frac (1) (1159816917404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1091149072620661542981889958171790181399757581937160388249853682779992758978376500712926833151716888614364515068769573478629939875908990848204800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1096516690694945525471823237967557773258621660836345019516679273622764265072362379884436271574063310720599847231863553922833265336 : Int) * 297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 - (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * 20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125) * (1091149072620661542981889958171790181399757581937160388249853682779992758978376500712926833151716888614364515068769573478629939875908990848204800000000000 : Int) = (58263057388017112579954426145179484435657507838809999771195964877846797977322033379461473924379283839794270422561974618600045925084554571184366885196497 : Int) * 20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 * 297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) = N3.frac (58263057388017112579954426145179484435657507838809999771195964877846797977322033379461473924379283839794270422561974618600045925084554571184366885196497) (1091149072620661542981889958171790181399757581937160388249853682779992758978376500712926833151716888614364515068769573478629939875908990848204800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G038082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1091149072620661542981889958171790181399757581937160388249853682779992758978376500712926833151716888614364515068769573478629939875908990848204800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10655752662311147880682519122771388490232007636105081916502477370898366786898208014774676104997235240374653467468452866002245506600673738752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((58263057388017112579954426145179484435657507838809999771195964877846797977322033379461473924379283839794270422561974618600045925084554571184366885196497 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1091149072620661542981889958171790181399757581937160388249853682779992758978376500712926833151716888614364515068769573478629939875908990848204800000000000) * (10655752662311147880682519122771388490232007636105081916502477370898366786898208014774676104997235240374653467468452866002245506600673738752000000000000000000000 : Int) = (22726989913680164087919322901690854454788022382255512040041549055852606801013926964953718254616924945180830305257636433019213464410662417613175408461711631298377 : Int) * 1091149072620661542981889958171790181399757581937160388249853682779992758978376500712926833151716888614364515068769573478629939875908990848204800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogK : Rat) * L2.lo)) = N3.frac (22726989913680164087919322901690854454788022382255512040041549055852606801013926964953718254616924945180830305257636433019213464410662417613175408461711631298377) (10655752662311147880682519122771388490232007636105081916502477370898366786898208014774676104997235240374653467468452866002245506600673738752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1096516690694945525471823237967557773258621660836345019516679273622764265072362379884436271574063310720599847231863553922833265336 : Int) * 297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 + (2078932608885716548401537648265710704655851056704023813153258690544758703922096359818679529211891607906402258470677826940107368881607 : Int) * 20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125) * (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 : Int) = (34957834432810267557119959166204843474361270355655126963203323576205783564267558266073822651884794287078752182069507845948197492321715181247092554196969 : Int) * 20535536990390442745126962972800937526089285106314516232486271371317696890756455038878080890383504875216844580294683322287548828125 * 297586110714725875358697261319579140381752067801043742249960095303634388812284500194434590859559151440281231382391701857808165420702452049510400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) = N3.frac (34957834432810267557119959166204843474361270355655126963203323576205783564267558266073822651884794287078752182069507845948197492321715181247092554196969) (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159816917404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((34957834432810267557119959166204843474361270355655126963203323576205783564267558266073822651884794287078752182069507845948197492321715181247092554196969 : Int) * 1159816917404 + (1 : Int) * 654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000) * (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 : Int) = (34957834433374744099708920560517040398111561326488359771572224250180757441443817981733597750079199189193566353825750459584552762157885742045812554196969 : Int) * 654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 * 1159816917404 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogUp - q11EdgeS000G038082F00LogDown) / q11EdgeS000G038082F00LogDown)) = N3.frac (34957834433374744099708920560517040398111561326488359771572224250180757441443817981733597750079199189193566353825750459584552762157885742045812554196969) (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G038082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (31967257986933443642047557368314165470696022908315245749507432112695100360694624044324028314991705721123960402405358598006736519802021216256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((34957834433374744099708920560517040398111561326488359771572224250180757441443817981733597750079199189193566353825750459584552762157885742045812554196969 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000) * (31967257986933443642047557368314165470696022908315245749507432112695100360694624044324028314991705721123960402405358598006736519802021216256000000000000000000000 : Int) = (68180969741068054595481617787305304600403347349301281346461278464967955527743945669424665523695145274341332341552287037726116044317482283679210127477698711450149 : Int) * 654689443572396925789133974903074108839854549162296232949912209667995655387025900427756099891030133168618709041261744087177963925545394508922880000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogUp - q11EdgeS000G038082F00LogDown) / q11EdgeS000G038082F00LogDown)) + ((q11EdgeS000G038082F00LogK : Rat) * L2.hi)) = N3.frac (68180969741068054595481617787305304600403347349301281346461278464967955527743945669424665523695145274341332341552287037726116044317482283679210127477698711450149) (31967257986933443642047557368314165470696022908315245749507432112695100360694624044324028314991705721123960402405358598006736519802021216256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10655752662311147880682519122771388490232007636105081916502477370898366786898208014774676104997235240374653467468452866002245506600673738752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345079739211 : Int) * 10655752662311147880682519122771388490232007636105081916502477370898366786898208014774676104997235240374653467468452866002245506600673738752000000000000000000000 ≤ (22726989913680164087919322901690854454788022382255512040041549055852606801013926964953718254616924945180830305257636433019213464410662417613175408461711631298377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9665326381935811486618792070635998379413252951028382891284737910637301591214587403631102421583044179638486149166369777879128930853481457278239899990843616919552 rfl
  have hInt114 : (22726989913680164087919322901690854454788022382255512040041549055852606801013926964953718254616924945180830305257636433019213464410662417613175408461711631298377 : Int) * 1099511627776 < ((2345079739211 : Int)+1) * 10655752662311147880682519122771388490232007636105081916502477370898366786898208014774676104997235240374653467468452866002245506600673738752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990426280375336394063727052135390110818754685076699025217739460261065195683620611143573683414191060736167318302083088123116575747192281473760100009156383080447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogK : Rat) * L2.lo))) = N3.frac (2345079739211) 1099511627776 := root129_rdn_cert (2345079739211 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (31967257986933443642047557368314165470696022908315245749507432112695100360694624044324028314991705721123960402405358598006736519802021216256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345079739213 : Int)-1) * 31967257986933443642047557368314165470696022908315245749507432112695100360694624044324028314991705721123960402405358598006736519802021216256000000000000000000000 < (68180969741068054595481617787305304600403347349301281346461278464967955527743945669424665523695145274341332341552287037726116044317482283679210127477698711450149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27333825377645477018138615763741040231892420951604926076111225660606742884242933616343636543406949099375804940847352677264712974058590442676975365051056467738623 rfl
  have hInt118 : (68180969741068054595481617787305304600403347349301281346461278464967955527743945669424665523695145274341332341552287037726116044317482283679210127477698711450149 : Int) * 1099511627776 ≤ (2345079739213 : Int) * 31967257986933443642047557368314165470696022908315245749507432112695100360694624044324028314991705721123960402405358598006736519802021216256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4633432609287966623908941604573125238803601956710319673396206452088357476451690427980391771584756621748155461558005920742023545743430773579024634948943532261376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogUp - q11EdgeS000G038082F00LogDown) / q11EdgeS000G038082F00LogDown)) + ((q11EdgeS000G038082F00LogK : Rat) * L2.hi))) = N3.frac (2345079739213) 1099511627776 := root129_rup_cert (2345079739213 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G038082F00LogPositive.lo = N3.frac (2345079739211) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G038082F00LogPositive.hi = N3.frac (2345079739213) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345079739211 : Int) * 1099511627776 = (2345079739211 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogK : Rat) * L2.lo))) = q11EdgeS000G038082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345079739213 : Int) * 1099511627776 = (2345079739213 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082F00LogY * q11EdgeS000G038082F00LogP6) / ((1 : Rat) - (q11EdgeS000G038082F00LogY ^ 2))))) + ((q11EdgeS000G038082F00LogUp - q11EdgeS000G038082F00LogDown) / q11EdgeS000G038082F00LogDown)) + ((q11EdgeS000G038082F00LogK : Rat) * L2.hi))) = q11EdgeS000G038082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G038082F00LogValue : QI := ⟨((2345079739211 : Rat) / 1099511627776), ((2345079739213 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F00LogValue_exact : logI q11EdgeS000G038082F00LogArgument = q11EdgeS000G038082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082F00LogArgument q11EdgeS000G038082F00LogK q11EdgeS000G038082F00LogPositive q11EdgeS000G038082F00LogValue q11EdgeS000G038082F00LogK_exact q11EdgeS000G038082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00LogArgument = N3.frac (825538127934679586492471878243902121972681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (825538127934679586492471878243902121972681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825538127934679586492471878243902121972680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F00LogPositive.lo = N3.frac (2345079739211) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082F00LogPositive.hi = N3.frac (2345079739213) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082F00LogValue.lo = N3.frac (2345079739211) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082F00LogValue.hi = N3.frac (2345079739213) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345079739211 : Int) * 1099511627776 = (2345079739211 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082F00LogPositive.lo = q11EdgeS000G038082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345079739213 : Int) * 1099511627776 = (2345079739213 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082F00LogPositive.hi = q11EdgeS000G038082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082F00AtanMagnitude : Rat := ((908345372605606415709 : Rat) / 21137928012500000000)
def q11EdgeS000G038082F00AtanReduced : Rat := ((21137928012500000000 : Rat) / 908345372605606415709)
def q11EdgeS000G038082F00AtanRatio : Rat := ((21137928012500000000 : Rat) / 908345372605606415709)
def q11EdgeS000G038082F00AtanDown : Rat := ((25586520653 : Rat) / 1099511627776)
def q11EdgeS000G038082F00AtanUp : Rat := ((12793260327 : Rat) / 549755813888)
def q11EdgeS000G038082F00AtanIndex : Nat := 0
theorem q11EdgeS000G038082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082F00AtanArgument = q11EdgeS000G038082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082F00AtanArgument = N3.frac (908345372605606415709) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (908345372605606415709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908345372605606415709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082F00AtanMagnitude = N3.frac (908345372605606415709) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908345372605606415709 : Int) * 21137928012500000000 = (908345372605606415709 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082F00AtanArgument = q11EdgeS000G038082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082F00AtanMagnitude = q11EdgeS000G038082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G038082F00AtanMagnitude = N3.frac (908345372605606415709) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (908345372605606415709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887207444593106415708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (908345372605606415709 : Int) = (21137928012500000000 : Int) * 1 * (908345372605606415709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082F00AtanMagnitude) = N3.frac (21137928012500000000) (908345372605606415709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082F00AtanReduced = N3.frac (21137928012500000000) (908345372605606415709) := rfl
  have hInt14 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 908345372605606415709 = (21137928012500000000 : Int) * 908345372605606415709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082F00AtanMagnitude) = q11EdgeS000G038082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082F00AtanIndex_exact : atIdx q11EdgeS000G038082F00AtanReduced = q11EdgeS000G038082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G038082F00AtanReduced = N3.frac (21137928012500000000) (908345372605606415709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908345372605606415709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908345372605606415708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 908345372605606415709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739241948505606415708 rfl
  have hBridge13 : q11EdgeS000G038082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082F00AtanIndex]
theorem q11EdgeS000G038082F00AtanRatio_exact : (q11EdgeS000G038082F00AtanReduced - (q11EdgeS000G038082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082F00AtanReduced * ((q11EdgeS000G038082F00AtanIndex : Rat) / 4)) = q11EdgeS000G038082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G038082F00AtanReduced = N3.frac (21137928012500000000) (908345372605606415709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 908345372605606415709) * (908345372605606415709 : Int) = (21137928012500000000 : Int) * 908345372605606415709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082F00AtanReduced - ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (908345372605606415709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908345372605606415709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082F00AtanReduced * ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082F00AtanReduced * ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (908345372605606415709 : Int) = (21137928012500000000 : Int) * 908345372605606415709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F00AtanReduced - ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F00AtanReduced * ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (908345372605606415709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082F00AtanRatio = N3.frac (21137928012500000000) (908345372605606415709) := rfl
  have hInt35 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908345372605606415709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 908345372605606415709 = (21137928012500000000 : Int) * 908345372605606415709 := rfl
  have hBridge38 : ((q11EdgeS000G038082F00AtanReduced - ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F00AtanReduced * ((q11EdgeS000G038082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082F00AtanDown_exact : rdn q11EdgeS000G038082F00AtanRatio = q11EdgeS000G038082F00AtanDown := by
  have hBridge1 : q11EdgeS000G038082F00AtanRatio = N3.frac (21137928012500000000) (908345372605606415709) := rfl
  have hInt2 : 0 < (908345372605606415709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25586520653 : Int) * 908345372605606415709 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605454496072367862023 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((25586520653 : Int)+1) * 908345372605606415709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302890876533238553685 rfl
  have hBridge5 : (rdn q11EdgeS000G038082F00AtanRatio) = N3.frac (25586520653) 1099511627776 := root129_rdn_cert (25586520653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25586520653 : Int) * 1099511627776 = (25586520653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082F00AtanRatio) = q11EdgeS000G038082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082F00AtanUp_exact : rup q11EdgeS000G038082F00AtanRatio = q11EdgeS000G038082F00AtanUp := by
  have hBridge1 : q11EdgeS000G038082F00AtanRatio = N3.frac (21137928012500000000) (908345372605606415709) := rfl
  have hInt2 : 0 < (908345372605606415709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25586520654 : Int)-1) * 908345372605606415709 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605454496072367862022 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (25586520654 : Int) * 908345372605606415709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302890876533238553686 rfl
  have hBridge5 : (rup q11EdgeS000G038082F00AtanRatio) = N3.frac (25586520654) 1099511627776 := root129_rup_cert (25586520654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F00AtanUp = N3.frac (12793260327) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25586520654 : Int) * 549755813888 = (12793260327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082F00AtanRatio) = q11EdgeS000G038082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082F00AtanH0 : Rat := ((8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G038082F00AtanH1 : Rat := ((2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G038082F00AtanH2 : Rat := ((1223951598625393847000911420964311979500457559726033214482925313450016411613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G038082F00AtanH3 : Rat := ((144627747638560219607164017033643206534315594864559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G038082F00AtanH4 : Rat := ((13292291985408783361850255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F00AtanP1 : Rat := ((654670039126395546409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082F00AtanP2 : Rat := ((428592860129756275609988514054029672795281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082F00AtanP3 : Rat := ((280586904510441314757182584381024952008116907527218024391695929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082F00AtanP4 : Rat := ((183691839754204826550103134671308844101345422027932155920068572347233127788135868961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082F00AtanP5 : Rat := ((120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082F00AtanP6 : Rat := ((78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082F00AtanH6_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 6 0 = q11EdgeS000G038082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082F00AtanH5_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 5 1 = q11EdgeS000G038082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-654670039126395546409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH6)) = q11EdgeS000G038082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F00AtanDown ^ 2) 5 0 q11EdgeS000G038082F00AtanH6 q11EdgeS000G038082F00AtanH5 q11EdgeS000G038082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_879a0f535321e3e1 : q11EdgeS000G038082F00AtanH4 = N3.frac (13292291985408783361850255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanH4_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 4 2 = q11EdgeS000G038082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH4 = N3.frac (13292291985408783361850255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_879a0f535321e3e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-654670039126395546409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-654670039126395546409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH5) = N3.frac (-654670039126395546409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-654670039126395546409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292291985408783361850255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH5)) = N3.frac (13292291985408783361850255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292291985408783361850255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292291985408783361850255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH5)) = q11EdgeS000G038082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F00AtanDown ^ 2) 4 1 q11EdgeS000G038082F00AtanH5 q11EdgeS000G038082F00AtanH4 q11EdgeS000G038082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bab26bd2a9e03bf2 : q11EdgeS000G038082F00AtanH3 = N3.frac (144627747638560219607164017033643206534315594864559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanH3_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 3 3 = q11EdgeS000G038082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH3 = N3.frac (144627747638560219607164017033643206534315594864559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bab26bd2a9e03bf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F00AtanH4 = N3.frac (13292291985408783361850255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_879a0f535321e3e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-654670039126395546409 : Int) * (13292291985408783361850255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8702065314167042142968772181258915945960984295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH4) = N3.frac (-8702065314167042142968772181258915945960984295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8702065314167042142968772181258915945960984295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144627747638560219607164017033643206534315594864559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH4)) = N3.frac (144627747638560219607164017033643206534315594864559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144627747638560219607164017033643206534315594864559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144627747638560219607164017033643206534315594864559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH4)) = q11EdgeS000G038082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F00AtanDown ^ 2) 3 2 q11EdgeS000G038082F00AtanH4 q11EdgeS000G038082F00AtanH3 q11EdgeS000G038082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f8cc40e8356254c : q11EdgeS000G038082F00AtanH2 = N3.frac (1223951598625393847000911420964311979500457559726033214482925313450016411613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanH2_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 2 4 = q11EdgeS000G038082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH2 = N3.frac (1223951598625393847000911420964311979500457559726033214482925313450016411613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f8cc40e8356254c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F00AtanH3 = N3.frac (144627747638560219607164017033643206534315594864559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bab26bd2a9e03bf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-654670039126395546409 : Int) * (144627747638560219607164017033643206534315594864559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-94683453205298680062749410106110393597756161754144699069556809153818631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH3) = N3.frac (-94683453205298680062749410106110393597756161754144699069556809153818631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-94683453205298680062749410106110393597756161754144699069556809153818631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223951598625393847000911420964311979500457559726033214482925313450016411613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH3)) = N3.frac (1223951598625393847000911420964311979500457559726033214482925313450016411613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223951598625393847000911420964311979500457559726033214482925313450016411613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223951598625393847000911420964311979500457559726033214482925313450016411613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH3)) = q11EdgeS000G038082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F00AtanDown ^ 2) 2 3 q11EdgeS000G038082F00AtanH3 q11EdgeS000G038082F00AtanH2 q11EdgeS000G038082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0a6c29142d72158 : q11EdgeS000G038082F00AtanH1 = N3.frac (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanH1_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 1 5 = q11EdgeS000G038082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH1 = N3.frac (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0a6c29142d72158
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F00AtanH2 = N3.frac (1223951598625393847000911420964311979500457559726033214482925313450016411613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f8cc40e8356254c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-654670039126395546409 : Int) * (1223951598625393847000911420964311979500457559726033214482925313450016411613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-801284440960900967292872421592758286201524581481391733967918800277061506135575184162842588047717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH2) = N3.frac (-801284440960900967292872421592758286201524581481391733967918800277061506135575184162842588047717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-801284440960900967292872421592758286201524581481391733967918800277061506135575184162842588047717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH2)) = N3.frac (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH2)) = q11EdgeS000G038082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F00AtanDown ^ 2) 1 4 q11EdgeS000G038082F00AtanH2 q11EdgeS000G038082F00AtanH1 q11EdgeS000G038082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dbe807e7229fc787 : q11EdgeS000G038082F00AtanH0 = N3.frac (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanH0_exact : hsum (-q11EdgeS000G038082F00AtanDown ^ 2) 0 6 = q11EdgeS000G038082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge8 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (-654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F00AtanH0 = N3.frac (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbe807e7229fc787
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F00AtanH1 = N3.frac (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0a6c29142d72158
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-654670039126395546409 : Int) * (2466263742047690244198957198204239934079922198740452557554865138234386721770504260092358367823697563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1614588980502372065294473669659606325184488715014947733718101497271735046426018800215527538118952317399934614654146701267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH1) = N3.frac (-1614588980502372065294473669659606325184488715014947733718101497271735046426018800215527538118952317399934614654146701267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1614588980502372065294473669659606325184488715014947733718101497271735046426018800215527538118952317399934614654146701267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH1)) = N3.frac (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F00AtanDown ^ 2)) * q11EdgeS000G038082F00AtanH1)) = q11EdgeS000G038082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F00AtanDown ^ 2) 0 5 q11EdgeS000G038082F00AtanH1 q11EdgeS000G038082F00AtanH0 q11EdgeS000G038082F00AtanH1_exact hBridge33
theorem q11EdgeS000G038082F00AtanP0_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b5dbfa0ca04d3ac9 : q11EdgeS000G038082F00AtanP1 = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanP1_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP1 = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5dbfa0ca04d3ac9
  have hBridge2 : q11EdgeS000G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge10 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (654670039126395546409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00AtanP0 * (q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (654670039126395546409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (654670039126395546409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F00AtanP0 * (q11EdgeS000G038082F00AtanDown ^ 2)) = q11EdgeS000G038082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00AtanDown ^ 2) 0 q11EdgeS000G038082F00AtanP0 q11EdgeS000G038082F00AtanP1 q11EdgeS000G038082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_364da1b7a3f4bbec : q11EdgeS000G038082F00AtanP2 = N3.frac (428592860129756275609988514054029672795281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanP2_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP2 = N3.frac (428592860129756275609988514054029672795281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_364da1b7a3f4bbec
  have hBridge2 : q11EdgeS000G038082F00AtanP1 = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5dbfa0ca04d3ac9
  have hBridge3 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge10 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (654670039126395546409 : Int) * (654670039126395546409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (428592860129756275609988514054029672795281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00AtanP1 * (q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (428592860129756275609988514054029672795281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428592860129756275609988514054029672795281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (428592860129756275609988514054029672795281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F00AtanP1 * (q11EdgeS000G038082F00AtanDown ^ 2)) = q11EdgeS000G038082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00AtanDown ^ 2) 1 q11EdgeS000G038082F00AtanP1 q11EdgeS000G038082F00AtanP2 q11EdgeS000G038082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffece413436b18e8 : q11EdgeS000G038082F00AtanP3 = N3.frac (280586904510441314757182584381024952008116907527218024391695929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanP3_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP3 = N3.frac (280586904510441314757182584381024952008116907527218024391695929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffece413436b18e8
  have hBridge2 : q11EdgeS000G038082F00AtanP2 = N3.frac (428592860129756275609988514054029672795281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_364da1b7a3f4bbec
  have hBridge3 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge10 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (428592860129756275609988514054029672795281 : Int) * (654670039126395546409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (280586904510441314757182584381024952008116907527218024391695929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00AtanP2 * (q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (280586904510441314757182584381024952008116907527218024391695929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280586904510441314757182584381024952008116907527218024391695929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (280586904510441314757182584381024952008116907527218024391695929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F00AtanP2 * (q11EdgeS000G038082F00AtanDown ^ 2)) = q11EdgeS000G038082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00AtanDown ^ 2) 2 q11EdgeS000G038082F00AtanP2 q11EdgeS000G038082F00AtanP3 q11EdgeS000G038082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_452b0ef4bbe6896b : q11EdgeS000G038082F00AtanP4 = N3.frac (183691839754204826550103134671308844101345422027932155920068572347233127788135868961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanP4_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP4 = N3.frac (183691839754204826550103134671308844101345422027932155920068572347233127788135868961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_452b0ef4bbe6896b
  have hBridge2 : q11EdgeS000G038082F00AtanP3 = N3.frac (280586904510441314757182584381024952008116907527218024391695929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffece413436b18e8
  have hBridge3 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge10 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280586904510441314757182584381024952008116907527218024391695929 : Int) * (654670039126395546409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (183691839754204826550103134671308844101345422027932155920068572347233127788135868961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00AtanP3 * (q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (183691839754204826550103134671308844101345422027932155920068572347233127788135868961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183691839754204826550103134671308844101345422027932155920068572347233127788135868961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (183691839754204826550103134671308844101345422027932155920068572347233127788135868961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F00AtanP3 * (q11EdgeS000G038082F00AtanDown ^ 2)) = q11EdgeS000G038082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00AtanDown ^ 2) 3 q11EdgeS000G038082F00AtanP3 q11EdgeS000G038082F00AtanP4 q11EdgeS000G038082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f605e8d9d636288 : q11EdgeS000G038082F00AtanP5 = N3.frac (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanP5_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP5 = N3.frac (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f605e8d9d636288
  have hBridge2 : q11EdgeS000G038082F00AtanP4 = N3.frac (183691839754204826550103134671308844101345422027932155920068572347233127788135868961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_452b0ef4bbe6896b
  have hBridge3 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge10 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183691839754204826550103134671308844101345422027932155920068572347233127788135868961 : Int) * (654670039126395546409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00AtanP4 * (q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F00AtanP4 * (q11EdgeS000G038082F00AtanDown ^ 2)) = q11EdgeS000G038082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00AtanDown ^ 2) 4 q11EdgeS000G038082F00AtanP4 q11EdgeS000G038082F00AtanP5 q11EdgeS000G038082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_768f2a7325512707 : q11EdgeS000G038082F00AtanP6 = N3.frac (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanP6_exact : (q11EdgeS000G038082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G038082F00AtanP6 = N3.frac (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_768f2a7325512707
  have hBridge2 : q11EdgeS000G038082F00AtanP5 = N3.frac (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f605e8d9d636288
  have hBridge3 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25586520653 : Int) * (25586520653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (654670039126395546409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F00AtanDown ^ 2) = (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanDown) := pow_two q11EdgeS000G038082F00AtanDown
  have hBridge10 : (q11EdgeS000G038082F00AtanDown ^ 2) = N3.frac (654670039126395546409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120257543919084854668151441936393369270956521356881554794816562849135884641727971936084314223857618111049 : Int) * (654670039126395546409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F00AtanP5 * (q11EdgeS000G038082F00AtanDown ^ 2)) = N3.frac (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F00AtanP5 * (q11EdgeS000G038082F00AtanDown ^ 2)) = q11EdgeS000G038082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F00AtanDown ^ 2) 5 q11EdgeS000G038082F00AtanP5 q11EdgeS000G038082F00AtanP6 q11EdgeS000G038082F00AtanP5_exact hBridge19
def q11EdgeS000G038082F00AtanSeries : QI := ⟨((3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Rat) / (45045 * 2 ^ 520)), ((3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082F00AtanShifted : QI := ⟨((3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Rat) / (45045 * 2 ^ 520)), ((3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082F00AtanPositive : QI := ⟨((4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G038082F00AtanValue : QI := ⟨((850763461325 : Rat) / 549755813888), ((425381730663 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3550c632855d3a8f : q11EdgeS000G038082F00AtanSeries.lo = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bb0af3b2bb4a11e : q11EdgeS000G038082F00AtanSeries.hi = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanSeries_exact : atser q11EdgeS000G038082F00AtanRatio = q11EdgeS000G038082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082F00AtanRatio q11EdgeS000G038082F00AtanDown q11EdgeS000G038082F00AtanUp q11EdgeS000G038082F00AtanH0 q11EdgeS000G038082F00AtanP6 q11EdgeS000G038082F00AtanSeries
    q11EdgeS000G038082F00AtanDown_exact q11EdgeS000G038082F00AtanUp_exact q11EdgeS000G038082F00AtanH0_exact q11EdgeS000G038082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00AtanDown = N3.frac (25586520653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F00AtanUp = N3.frac (12793260327) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082F00AtanH0 = N3.frac (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbe807e7229fc787
  have hBridge7 : q11EdgeS000G038082F00AtanP6 = N3.frac (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_768f2a7325512707
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25586520653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25586520653 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25586520653 : Int) * (8945881238590635891092465457320776538227246083438244524224516568916072275241928720591505621577558633608004556270915917846573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (228893975070484525839840426156427138941349275921206004769134751999511781094118309780968424962859806420129668485143890795207791349772169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanH0) = N3.frac (228893975070484525839840426156427138941349275921206004769134751999511781094118309780968424962859806420129668485143890795207791349772169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25586520653 : Int) * (78729010982751512623365082039422238453470184335781039886888118408874054056939372387568021715021916099426089545874292795173041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) = N3.frac (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) / (13 : Rat)) = N3.frac (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((228893975070484525839840426156427138941349275921206004769134751999511781094118309780968424962859806420129668485143890795207791349772169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanH0) - ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) / (13 : Rat))) = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((228893975070484525839840426156427138941349275921206004769134751999511781094118309780968424962859806420129668485143890795207791349772169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2014401465500435404504720881960716464377205651027178663951679625568965482603717689563367108053760736625598841612539983545464112255315773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3597305873420168040574047710613303475654579400253202021993178412235990876562259190042686793118318111834167000841117021656139550967351726739822493752341192958117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanH0) + ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) / (13 : Rat))) = N3.frac (3597305873420168040574047710613303475654579400253202021993178412235990876562259190042686793118318111834167000841117021656139550967351726739822493752341192958117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12793260327 : Int) * 1099511627776 - (25586520653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082F00AtanUp - q11EdgeS000G038082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3597305873420168040574047710613303475654579400253202021993178412235990876562259190042686793118318111834167000841117021656139550967351726739822493752341192958117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanH0) + ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F00AtanUp - q11EdgeS000G038082F00AtanDown)) = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082F00AtanSeries.lo = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3550c632855d3a8f
  have hBridge52 : q11EdgeS000G038082F00AtanSeries.hi = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bb0af3b2bb4a11e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanH0) - ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) / (13 : Rat))) = q11EdgeS000G038082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanH0) + ((q11EdgeS000G038082F00AtanDown * q11EdgeS000G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F00AtanUp - q11EdgeS000G038082F00AtanDown)) = q11EdgeS000G038082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_40cc7b9c73172618 : q11EdgeS000G038082F00AtanShifted.lo = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1602094e010e2d99 : q11EdgeS000G038082F00AtanShifted.hi = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanShifted_exact : atanS q11EdgeS000G038082F00AtanReduced = q11EdgeS000G038082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082F00AtanReduced q11EdgeS000G038082F00AtanRatio q11EdgeS000G038082F00AtanIndex q11EdgeS000G038082F00AtanSeries q11EdgeS000G038082F00AtanShifted
    q11EdgeS000G038082F00AtanIndex_exact q11EdgeS000G038082F00AtanRatio_exact q11EdgeS000G038082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00AtanSeries.lo = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3550c632855d3a8f
  have hBridge5 : q11EdgeS000G038082F00AtanSeries.hi = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bb0af3b2bb4a11e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082F00AtanSeries.lo) = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082F00AtanSeries.hi) = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082F00AtanShifted.lo = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40cc7b9c73172618
  have hBridge17 : q11EdgeS000G038082F00AtanShifted.hi = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1602094e010e2d99
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082F00AtanSeries.lo) = q11EdgeS000G038082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082F00AtanSeries.hi) = q11EdgeS000G038082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_173da3f5ddf7c2e0 : q11EdgeS000G038082F00AtanPositive.lo = N3.frac (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22cb29527d4b327a : q11EdgeS000G038082F00AtanPositive.hi = N3.frac (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F00AtanPositive_exact : atanP q11EdgeS000G038082F00AtanMagnitude = q11EdgeS000G038082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082F00AtanMagnitude q11EdgeS000G038082F00AtanReduced q11EdgeS000G038082F00AtanShifted q11EdgeS000G038082F00AtanPositive
    q11EdgeS000G038082F00AtanReduced_exact q11EdgeS000G038082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00AtanMagnitude = N3.frac (908345372605606415709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (908345372605606415709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887207444593106415708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082F00AtanShifted.lo = N3.frac (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40cc7b9c73172618
  have hBridge24 : q11EdgeS000G038082F00AtanShifted.hi = N3.frac (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1602094e010e2d99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3597305873560787204023031580675887522870612576495647625329522037726441601808584060017823135476637300246661996682011425768503312295677180804296034563963033936037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F00AtanShifted.hi) = N3.frac (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3597305873420168040560087908457385458301361684541214256895044377074372528421074050237493862323874348245492866782304459751324150994976824653852427454411854651227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F00AtanShifted.lo) = N3.frac (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082F00AtanPositive.lo = N3.frac (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_173da3f5ddf7c2e0
  have hBridge46 : q11EdgeS000G038082F00AtanPositive.hi = N3.frac (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22cb29527d4b327a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F00AtanShifted.hi) = q11EdgeS000G038082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F00AtanShifted.lo) = q11EdgeS000G038082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082F00AtanValue_exact : atanI q11EdgeS000G038082F00AtanArgument = q11EdgeS000G038082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082F00AtanArgument q11EdgeS000G038082F00AtanMagnitude q11EdgeS000G038082F00AtanPositive q11EdgeS000G038082F00AtanValue
    q11EdgeS000G038082F00AtanMagnitude_exact q11EdgeS000G038082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00AtanArgument = N3.frac (908345372605606415709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (908345372605606415709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908345372605606415709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F00AtanPositive.lo = N3.frac (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_173da3f5ddf7c2e0
  have hBridge10 : q11EdgeS000G038082F00AtanPositive.hi = N3.frac (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22cb29527d4b327a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701526922650 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1976951370347491825722597336640632213635829377996441668328383429215686779715200865403601688653619692881492199023641184504688596926636570666791440282056013760112748749737951232 rfl
  have hInt13 : (4563661431294653951347547987721443042771563660555251895872266204300007256486038077179706435521639509095731246915688259839525256843631043165811470289202087455100086821185061807 : Int) * 1099511627776 < ((1701526922650 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 972046228306142384972285261231351862596143441283755400517113764302120157465770441090736337522787362295741614706877683467515229495551579934952230223212824639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G038082F00AtanPositive.lo) = N3.frac (1701526922650) 1099511627776 := root129_rdn_cert (1701526922650 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701526922652 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1976951386852535845847337641020041169341299260130102084913752628667396544306618423125668655110466085222542110087170434892304201186592842992721775531076871865878453218101428223 rfl
  have hInt17 : (4563661431297336049054075806376837794341266766399577662666742368991731214574015372598977165633584308407766252054728158084183916629231199840695293817170861675302599424199687249 : Int) * 1099511627776 ≤ (1701526922652 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 972046211801098364847544956851942906890673559150094983931744564850410392874352883368669371065940969954691703643348433079899625235595307609021894974191966534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G038082F00AtanPositive.hi) = N3.frac (1701526922652) 1099511627776 := root129_rup_cert (1701526922652 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082F00AtanValue.lo = N3.frac (850763461325) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082F00AtanValue.hi = N3.frac (425381730663) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701526922650 : Int) * 549755813888 = (850763461325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082F00AtanPositive.lo) = q11EdgeS000G038082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701526922652 : Int) * 274877906944 = (425381730663 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082F00AtanPositive.hi) = q11EdgeS000G038082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082F00 : EV := ⟨⟨((40884976467 : Rat) / 137438953472), ((81769952935 : Rat) / 274877906944)⟩, ⟨((2345079739211 : Rat) / 2199023255552), ((2345079739213 : Rat) / 2199023255552)⟩, ⟨((850763461325 : Rat) / 549755813888), ((425381730663 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G038082F00AtU_exact : edge q11EdgeS000G038082F00U q11EdgeS000G038082Y = q11EdgeS000G038082F00 := by
  refine q11Edge082_exact q11EdgeS000G038082F00U q11EdgeS000G038082Y q11EdgeS000G038082F00LogArgument q11EdgeS000G038082F00AtanArgument q11EdgeS000G038082F00LogValue q11EdgeS000G038082F00AtanValue q11EdgeS000G038082F00
    q11EdgeS000G038082F00LogArgument_exact q11EdgeS000G038082F00AtanArgument_exact q11EdgeS000G038082F00LogValue_exact q11EdgeS000G038082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F00U = N3.frac (908345372605606415709) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (908345372605606415709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908345372605606415709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082F00LogValue.lo = N3.frac (2345079739211) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082F00LogValue.hi = N3.frac (2345079739213) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345079739211 : Int) * (2199023255552 : Int) = (2345079739211 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) = N3.frac (2345079739211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345079739213 : Int) * (2199023255552 : Int) = (2345079739213 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) = N3.frac (2345079739213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082F00AtanValue.lo = N3.frac (850763461325) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082F00AtanValue.hi = N3.frac (425381730663) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345079739211 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146056483659 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) - (1 : Rat)) = N3.frac (146056483659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908345372605606415709 : Int) * (146056483659 : Int) * (687794328759860197826137948160000 : Int) = (132669731070699019707787119399231 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) - (1 : Rat))) = N3.frac (132669731070699019707787119399231) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (850763461325 : Int) * (1074678638687281559103340544 : Int) = (112396105007207361666015625 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.lo) = N3.frac (112396105007207361666015625) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((132669731070699019707787119399231 : Int) * 1074678638687281559103340544 + (112396105007207361666015625 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (204603238275311731174037119399231 : Int) * 687794328759860197826137948160000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.lo)) = N3.frac (204603238275311731174037119399231) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345079739213 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146056483661 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) - (1 : Rat)) = N3.frac (146056483661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908345372605606415709 : Int) * (146056483661 : Int) * (687794328759860197826137948160000 : Int) = (132669731072515710452998332230649 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) - (1 : Rat))) = N3.frac (132669731072515710452998332230649) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (425381730663 : Int) * (537339319343640779551670272 : Int) = (56198052503669736858046875 : Int) * 62554529791656041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.hi) = N3.frac (56198052503669736858046875) (537339319343640779551670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((132669731072515710452998332230649 : Int) * 537339319343640779551670272 + (56198052503669736858046875 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (204603238277212973631298332230649 : Int) * 687794328759860197826137948160000 * 537339319343640779551670272 := rfl
  have hBridge77 : ((q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.hi)) = N3.frac (204603238277212973631298332230649) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (327079811736 : Int) * 687794328759860197826137948160000 ≤ (204603238275311731174037119399231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465224518341160155956416406880256 rfl
  have hInt80 : (204603238275311731174037119399231 : Int) * 1099511627776 < ((327079811736 : Int)+1) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222569810418700041869721541279743 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.lo))) = N3.frac (327079811736) 1099511627776 := root129_rdn_cert (327079811736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((327079811740 : Int)-1) * 687794328759860197826137948160000 < (204603238277212973631298332230649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492279721041697793578385616666623 rfl
  have hInt84 : (204603238277212973631298332230649 : Int) * 1099511627776 ≤ (327079811740 : Int) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195514607718162404247752331493376 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.hi))) = N3.frac (327079811740) 1099511627776 := root129_rup_cert (327079811740 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082F00.g.lo = N3.frac (40884976467) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (327079811736 : Int) * 137438953472 = (40884976467 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.lo))) = q11EdgeS000G038082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082F00.g.hi = N3.frac (81769952935) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (327079811740 : Int) * 274877906944 = (81769952935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F00AtanValue.hi))) = q11EdgeS000G038082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082F00.l.lo = N3.frac (2345079739211) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345079739211 : Int) * 2199023255552 = (2345079739211 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.lo) = q11EdgeS000G038082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082F00.l.hi = N3.frac (2345079739213) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345079739213 : Int) * 2199023255552 = (2345079739213 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F00LogValue.hi) = q11EdgeS000G038082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082F00.a.lo = N3.frac (850763461325) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850763461325 : Int) * 549755813888 = (850763461325 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082F00AtanValue.lo = q11EdgeS000G038082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082F00.a.hi = N3.frac (425381730663) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425381730663 : Int) * 274877906944 = (425381730663 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G038082F00AtanValue.hi = q11EdgeS000G038082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082F00_exact : edge (q11EdgeS000G038082X + frequencyEdge 0) q11EdgeS000G038082Y = q11EdgeS000G038082F00 := by
  rw [q11EdgeS000G038082F00U_exact]
  exact q11EdgeS000G038082F00AtU_exact

end Li2Lean.P0.Q11Data
end
