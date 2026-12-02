/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082F02U : Rat := ((24785085497882002056869 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082F02LogArgument : Rat := ((617124545313342108172136469886107146710083161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082F02AtanArgument : Rat := ((24785085497882002056869 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082F02U_exact : q11EdgeS003G023082X + frequencyEdge 2 = q11EdgeS003G023082F02U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 2 + (5 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (24785085497882002056869 : Int) * 5107705122938974405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G023082X + frequencyEdge 2) = N3.frac (24785085497882002056869) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082F02U = N3.frac (24785085497882002056869) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24785085497882002056869 : Int) * 5107705122938974405000 = (24785085497882002056869 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X + frequencyEdge 2) = q11EdgeS003G023082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082F02LogArgument_exact : q11EdgeS003G023082F02U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082F02LogArgument := by
  have hBridge1 : q11EdgeS003G023082F02U = N3.frac (24785085497882002056869) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24785085497882002056869 : Int) * (24785085497882002056869 : Int) * (26088651622897043640572477753245104025000000 : Int) = (614300463137320729785833969886107146710083161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082F02U * q11EdgeS003G023082F02U) = N3.frac (614300463137320729785833969886107146710083161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02U ^ 2) = (q11EdgeS003G023082F02U * q11EdgeS003G023082F02U) := pow_two q11EdgeS003G023082F02U
  have hBridge8 : (q11EdgeS003G023082F02U ^ 2) = N3.frac (614300463137320729785833969886107146710083161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((614300463137320729785833969886107146710083161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (617124545313342108172136469886107146710083161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082F02U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (617124545313342108172136469886107146710083161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082F02LogArgument = N3.frac (617124545313342108172136469886107146710083161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (617124545313342108172136469886107146710083161 : Int) * 26088651622897043640572477753245104025000000 = (617124545313342108172136469886107146710083161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082F02U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082F02AtanArgument_exact : q11EdgeS003G023082F02U / q11EdgeS003G023082Y = q11EdgeS003G023082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G023082F02U = N3.frac (24785085497882002056869) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24785085497882002056869 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (24785085497882002056869 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082F02U / q11EdgeS003G023082Y) = N3.frac (24785085497882002056869) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082F02AtanArgument = N3.frac (24785085497882002056869) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24785085497882002056869 : Int) * 1680500573050000000000 = (24785085497882002056869 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082F02U / q11EdgeS003G023082Y) = q11EdgeS003G023082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082F02LogK : Int := 5
def q11EdgeS003G023082F02LogDown : Rat := ((203194076719 : Rat) / 274877906944)
def q11EdgeS003G023082F02LogUp : Rat := ((812776306877 : Rat) / 1099511627776)
def q11EdgeS003G023082F02LogY : Rat := ((-71683830225 : Rat) / 478071983663)
theorem q11EdgeS003G023082F02LogK_exact : logRed q11EdgeS003G023082F02LogArgument = q11EdgeS003G023082F02LogK := by
  have hBridge1 : q11EdgeS003G023082F02LogArgument = N3.frac (617124545313342108172136469886107146710083161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1589405618258601676779864198961136467233559 : Int) * 617124545313342108172136469886107146710083161 + (37597237054039442256705564667605586159415700 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082F02LogArgument.num = (617124545313342108172136469886107146710083161 : Int) ∧ q11EdgeS003G023082F02LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (-1589405618258601676779864198961136467233559) (37597237054039442256705564667605586159415700) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 617124545313342108172136469886107146710083161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (617124545313342108172136469886107146710083161 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 617124545313342108172136469886107146710083161 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (417418425966352698249159644051921664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (617124545313342108172136469886107146710083161 : Int) * 1 * (417418425966352698249159644051921664400000000 : Int) = (617124545313342108172136469886107146710083161 : Int) * 26088651622897043640572477753245104025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082F02LogArgument / pow2z (4 : Int)) = N3.frac (617124545313342108172136469886107146710083161) (417418425966352698249159644051921664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (417418425966352698249159644051921664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417418425966352698249159644051921664399999999 rfl
  have hInt41 : (4 : Int) * 417418425966352698249159644051921664400000000 < (617124545313342108172136469886107146710083161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181699932074615531519770833450634782530249482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G023082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G023082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 617124545313342108172136469886107146710083161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G023082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G023082F02LogDown_exact : rdn (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK) = q11EdgeS003G023082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogArgument = N3.frac (617124545313342108172136469886107146710083161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834836851932705396498319288103843328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (617124545313342108172136469886107146710083161 : Int) * 1 * (834836851932705396498319288103843328800000000 : Int) = (617124545313342108172136469886107146710083161 : Int) * 26088651622897043640572477753245104025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK) = N3.frac (617124545313342108172136469886107146710083161) (834836851932705396498319288103843328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (834836851932705396498319288103843328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (812776306876 : Int) * 834836851932705396498319288103843328800000000 ≤ (617124545313342108172136469886107146710083161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146318281890028485968852643376210674637479936 rfl
  have hInt18 : (617124545313342108172136469886107146710083161 : Int) * 1099511627776 < ((812776306876 : Int)+1) * 834836851932705396498319288103843328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688518570042676910529466644727632654162520063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK)) = N3.frac (812776306876) 1099511627776 := root129_rdn_cert (812776306876 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F02LogDown = N3.frac (203194076719) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812776306876 : Int) * 274877906944 = (203194076719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK)) = q11EdgeS003G023082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F02LogUp_exact : rup (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK) = q11EdgeS003G023082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogArgument = N3.frac (617124545313342108172136469886107146710083161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834836851932705396498319288103843328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (617124545313342108172136469886107146710083161 : Int) * 1 * (834836851932705396498319288103843328800000000 : Int) = (617124545313342108172136469886107146710083161 : Int) * 26088651622897043640572477753245104025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK) = N3.frac (617124545313342108172136469886107146710083161) (834836851932705396498319288103843328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (834836851932705396498319288103843328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((812776306877 : Int)-1) * 834836851932705396498319288103843328800000000 < (617124545313342108172136469886107146710083161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146318281890028485968852643376210674637479935 rfl
  have hInt18 : (617124545313342108172136469886107146710083161 : Int) * 1099511627776 ≤ (812776306877 : Int) * 834836851932705396498319288103843328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688518570042676910529466644727632654162520064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK)) = N3.frac (812776306877) 1099511627776 := root129_rup_cert (812776306877 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082F02LogUp = N3.frac (812776306877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812776306877 : Int) * 1099511627776 = (812776306877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082F02LogArgument / pow2z q11EdgeS003G023082F02LogK)) = q11EdgeS003G023082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082F02LogY_exact : logCoordinate q11EdgeS003G023082F02LogDown = q11EdgeS003G023082F02LogY := by
  have hBridge1 : q11EdgeS003G023082F02LogDown = N3.frac (203194076719) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((203194076719 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-71683830225 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082F02LogDown - (1 : Rat)) = N3.frac (-71683830225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((203194076719 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (478071983663 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082F02LogDown + (1 : Rat)) = N3.frac (478071983663) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-71683830225 : Int) * 274877906944 * (478071983663 : Int) = (-71683830225 : Int) * 274877906944 * (478071983663 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082F02LogDown - (1 : Rat)) / (q11EdgeS003G023082F02LogDown + (1 : Rat))) = N3.frac (-71683830225) (478071983663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082F02LogDown = ((q11EdgeS003G023082F02LogDown - (1 : Rat)) / (q11EdgeS003G023082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082F02LogDown = N3.frac (-71683830225) (478071983663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt23 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-71683830225 : Int) * 478071983663 = (-71683830225 : Int) * 478071983663 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082F02LogDown = q11EdgeS003G023082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082F02LogH0 : Rat := ((6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964 : Rat) / 6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339)
def q11EdgeS003G023082F02LogH1 : Rat := ((30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331 : Rat) / 90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993)
def q11EdgeS003G023082F02LogH2 : Rat := ((133473099389555177669577150901927072619749324503648604030435726983384224 : Rat) / 656632615969315133265443440345048400997954072446195008936992631313905495)
def q11EdgeS003G023082F02LogH3 : Rat := ((584833093160533336356327781905442079878779514871 : Rat) / 4022202202836200513723096989905370270895506451597)
def q11EdgeS003G023082F02LogH4 : Rat := ((2560328180839772739828884 : Rat) / 22626729334784098150859331)
def q11EdgeS003G023082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F02LogP1 : Rat := ((5138571515726623550625 : Rat) / 228552821563475738897569)
def q11EdgeS003G023082F02LogP2 : Rat := ((26404917222237009384267552678072881937890625 : Rat) / 52236392244625980697702558310459354167474109761)
def q11EdgeS003G023082F02LogP3 : Rat := ((135683555513306455706766003294385210361923309866783391660400390625 : Rat) / 11938774835805729695735335279000880018144619499021727435218047842071009)
def q11EdgeS003G023082F02LogP4 : Rat := ((697219653513188623628900008578308608552868589375639837780576244556558192920074462890625 : Rat) / 2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121)
def q11EdgeS003G023082F02LogP5 : Rat := ((3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625 : Rat) / 623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849)
def q11EdgeS003G023082F02LogP6 : Rat := ((18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625 : Rat) / 142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081)
theorem q11EdgeS003G023082F02LogH6_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 6 0 = q11EdgeS003G023082F02LogH6 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082F02LogH5_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 5 1 = q11EdgeS003G023082F02LogH5 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5138571515726623550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 228552821563475738897569 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH6)) = q11EdgeS003G023082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 5 0 q11EdgeS003G023082F02LogH6 q11EdgeS003G023082F02LogH5 q11EdgeS003G023082F02LogH6_exact hBridge32
theorem q11EdgeS003G023082F02LogH4_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 4 2 = q11EdgeS003G023082F02LogH4 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH4 = N3.frac (2560328180839772739828884) (22626729334784098150859331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2514081037198233127873259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5138571515726623550625 : Int) * (1 : Int) * (2514081037198233127873259 : Int) = (5138571515726623550625 : Int) * 228552821563475738897569 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH5) = N3.frac (5138571515726623550625) (2514081037198233127873259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2514081037198233127873259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22626729334784098150859331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2514081037198233127873259 + (5138571515726623550625 : Int) * 9) * (22626729334784098150859331 : Int) = (2560328180839772739828884 : Int) * 9 * 2514081037198233127873259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH5)) = N3.frac (2560328180839772739828884) (22626729334784098150859331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22626729334784098150859331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22626729334784098150859331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2560328180839772739828884 : Int) * 22626729334784098150859331 = (2560328180839772739828884 : Int) * 22626729334784098150859331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH5)) = q11EdgeS003G023082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 4 1 q11EdgeS003G023082F02LogH5 q11EdgeS003G023082F02LogH4 q11EdgeS003G023082F02LogH5_exact hBridge32
theorem q11EdgeS003G023082F02LogH3_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 3 3 = q11EdgeS003G023082F02LogH3 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH3 = N3.frac (584833093160533336356327781905442079878779514871) (4022202202836200513723096989905370270895506451597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F02LogH4 = N3.frac (2560328180839772739828884) (22626729334784098150859331) := rfl
  have hInt19 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22626729334784098150859331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (574600314690885787674728141415052895842215207371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5138571515726623550625 : Int) * (2560328180839772739828884 : Int) * (574600314690885787674728141415052895842215207371 : Int) = (1461825495663935525942805784341312005223472500 : Int) * 228552821563475738897569 * 22626729334784098150859331 := rfl
  have hBridge23 : ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH4) = N3.frac (1461825495663935525942805784341312005223472500) (574600314690885787674728141415052895842215207371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574600314690885787674728141415052895842215207371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4022202202836200513723096989905370270895506451597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 574600314690885787674728141415052895842215207371 + (1461825495663935525942805784341312005223472500 : Int) * 7) * (4022202202836200513723096989905370270895506451597 : Int) = (584833093160533336356327781905442079878779514871 : Int) * 7 * 574600314690885787674728141415052895842215207371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH4)) = N3.frac (584833093160533336356327781905442079878779514871) (4022202202836200513723096989905370270895506451597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4022202202836200513723096989905370270895506451597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4022202202836200513723096989905370270895506451597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584833093160533336356327781905442079878779514871 : Int) * 4022202202836200513723096989905370270895506451597 = (584833093160533336356327781905442079878779514871 : Int) * 4022202202836200513723096989905370270895506451597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH4)) = q11EdgeS003G023082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 3 2 q11EdgeS003G023082F02LogH4 q11EdgeS003G023082F02LogH3 q11EdgeS003G023082F02LogH4_exact hBridge32
theorem q11EdgeS003G023082F02LogH2_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 2 4 = q11EdgeS003G023082F02LogH2 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH2 = N3.frac (133473099389555177669577150901927072619749324503648604030435726983384224) (656632615969315133265443440345048400997954072446195008936992631313905495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F02LogH3 = N3.frac (584833093160533336356327781905442079878779514871) (4022202202836200513723096989905370270895506451597) := rfl
  have hInt19 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4022202202836200513723096989905370270895506451597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131326523193863026653088688069009680199590814489239001787398526262781099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5138571515726623550625 : Int) * (584833093160533336356327781905442079878779514871 : Int) * (131326523193863026653088688069009680199590814489239001787398526262781099 : Int) = (429315239138430203297692566583478484031702002881920448607440144120625 : Int) * 228552821563475738897569 * 4022202202836200513723096989905370270895506451597 := rfl
  have hBridge23 : ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH3) = N3.frac (429315239138430203297692566583478484031702002881920448607440144120625) (131326523193863026653088688069009680199590814489239001787398526262781099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131326523193863026653088688069009680199590814489239001787398526262781099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (656632615969315133265443440345048400997954072446195008936992631313905495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131326523193863026653088688069009680199590814489239001787398526262781099 + (429315239138430203297692566583478484031702002881920448607440144120625 : Int) * 5) * (656632615969315133265443440345048400997954072446195008936992631313905495 : Int) = (133473099389555177669577150901927072619749324503648604030435726983384224 : Int) * 5 * 131326523193863026653088688069009680199590814489239001787398526262781099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH3)) = N3.frac (133473099389555177669577150901927072619749324503648604030435726983384224) (656632615969315133265443440345048400997954072446195008936992631313905495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (656632615969315133265443440345048400997954072446195008936992631313905495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (656632615969315133265443440345048400997954072446195008936992631313905495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133473099389555177669577150901927072619749324503648604030435726983384224 : Int) * 656632615969315133265443440345048400997954072446195008936992631313905495 = (133473099389555177669577150901927072619749324503648604030435726983384224 : Int) * 656632615969315133265443440345048400997954072446195008936992631313905495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH3)) = q11EdgeS003G023082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 2 3 q11EdgeS003G023082F02LogH3 q11EdgeS003G023082F02LogH2 q11EdgeS003G023082F02LogH3_exact hBridge32
theorem q11EdgeS003G023082F02LogH1_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 1 5 = q11EdgeS003G023082F02LogH1 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH1 = N3.frac (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331) (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F02LogH2 = N3.frac (133473099389555177669577150901927072619749324503648604030435726983384224) (656632615969315133265443440345048400997954072446195008936992631313905495) := rfl
  have hInt19 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (656632615969315133265443440345048400997954072446195008936992631313905495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30015047422078634322672310132216466545047508838224619141145542789430672763276748510634230248331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5138571515726623550625 : Int) * (133473099389555177669577150901927072619749324503648604030435726983384224 : Int) * (30015047422078634322672310132216466545047508838224619141145542789430672763276748510634230248331 : Int) = (137172213327783364377003066591423975280381995199342940981719536828610989050659825044298068000 : Int) * 228552821563475738897569 * 656632615969315133265443440345048400997954072446195008936992631313905495 := rfl
  have hBridge23 : ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH2) = N3.frac (137172213327783364377003066591423975280381995199342940981719536828610989050659825044298068000) (30015047422078634322672310132216466545047508838224619141145542789430672763276748510634230248331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30015047422078634322672310132216466545047508838224619141145542789430672763276748510634230248331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30015047422078634322672310132216466545047508838224619141145542789430672763276748510634230248331 + (137172213327783364377003066591423975280381995199342940981719536828610989050659825044298068000 : Int) * 3) * (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 : Int) = (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331 : Int) * 3 * 30015047422078634322672310132216466545047508838224619141145542789430672763276748510634230248331 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH2)) = N3.frac (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331) (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331 : Int) * 90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 = (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331 : Int) * 90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH2)) = q11EdgeS003G023082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 1 4 q11EdgeS003G023082F02LogH2 q11EdgeS003G023082F02LogH1 q11EdgeS003G023082F02LogH2_exact hBridge32
theorem q11EdgeS003G023082F02LogH0_exact : hsum (q11EdgeS003G023082F02LogY ^ 2) 0 6 = q11EdgeS003G023082F02LogH0 := by
  have hBridge1 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt2 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge6 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge8 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082F02LogH0 = N3.frac (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964) (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082F02LogH1 = N3.frac (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331) (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993) := rfl
  have hInt19 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5138571515726623550625 : Int) * (30426564062061984415803319331990738470888654823822647964090701399916505730428727985767124452331 : Int) * (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) = (52116358470247687765171784845620287068331637317231766602421755796312864225156439945911184188909488128471336592585625 : Int) * 228552821563475738897569 * 90045142266235902968016930396649399635142526514673857423436628368292018289830245531902690744993 := rfl
  have hBridge23 : ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH1) = N3.frac (52116358470247687765171784845620287068331637317231766602421755796312864225156439945911184188909488128471336592585625) (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 + (52116358470247687765171784845620287068331637317231766602421755796312864225156439945911184188909488128471336592585625 : Int) * 1) * (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) = (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964 : Int) * 1 * 6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH1)) = N3.frac (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964) (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964 : Int) * 6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 = (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964 : Int) * 6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082F02LogY ^ 2) * q11EdgeS003G023082F02LogH1)) = q11EdgeS003G023082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 0 5 q11EdgeS003G023082F02LogH1 q11EdgeS003G023082F02LogH0 q11EdgeS003G023082F02LogH1_exact hBridge32
theorem q11EdgeS003G023082F02LogP0_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F02LogP0 := by
  have hBridge1 : q11EdgeS003G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082F02LogP1_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F02LogP1 := by
  have hBridge1 : q11EdgeS003G023082F02LogP1 = N3.frac (5138571515726623550625) (228552821563475738897569) := rfl
  have hBridge2 : q11EdgeS003G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt4 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge8 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge10 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5138571515726623550625 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 1 * 228552821563475738897569 := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogP0 * (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5138571515726623550625 : Int) * 228552821563475738897569 = (5138571515726623550625 : Int) * 228552821563475738897569 := rfl
  have hBridge19 : (q11EdgeS003G023082F02LogP0 * (q11EdgeS003G023082F02LogY ^ 2)) = q11EdgeS003G023082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 0 q11EdgeS003G023082F02LogP0 q11EdgeS003G023082F02LogP1 q11EdgeS003G023082F02LogP0_exact hBridge19
theorem q11EdgeS003G023082F02LogP2_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F02LogP2 := by
  have hBridge1 : q11EdgeS003G023082F02LogP2 = N3.frac (26404917222237009384267552678072881937890625) (52236392244625980697702558310459354167474109761) := rfl
  have hBridge2 : q11EdgeS003G023082F02LogP1 = N3.frac (5138571515726623550625) (228552821563475738897569) := rfl
  have hBridge3 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt4 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge8 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge10 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge9.trans hBridge8
  have hInt11 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52236392244625980697702558310459354167474109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5138571515726623550625 : Int) * (5138571515726623550625 : Int) * (52236392244625980697702558310459354167474109761 : Int) = (26404917222237009384267552678072881937890625 : Int) * 228552821563475738897569 * 228552821563475738897569 := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogP1 * (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (26404917222237009384267552678072881937890625) (52236392244625980697702558310459354167474109761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52236392244625980697702558310459354167474109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52236392244625980697702558310459354167474109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26404917222237009384267552678072881937890625 : Int) * 52236392244625980697702558310459354167474109761 = (26404917222237009384267552678072881937890625 : Int) * 52236392244625980697702558310459354167474109761 := rfl
  have hBridge19 : (q11EdgeS003G023082F02LogP1 * (q11EdgeS003G023082F02LogY ^ 2)) = q11EdgeS003G023082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 1 q11EdgeS003G023082F02LogP1 q11EdgeS003G023082F02LogP2 q11EdgeS003G023082F02LogP1_exact hBridge19
theorem q11EdgeS003G023082F02LogP3_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F02LogP3 := by
  have hBridge1 : q11EdgeS003G023082F02LogP3 = N3.frac (135683555513306455706766003294385210361923309866783391660400390625) (11938774835805729695735335279000880018144619499021727435218047842071009) := rfl
  have hBridge2 : q11EdgeS003G023082F02LogP2 = N3.frac (26404917222237009384267552678072881937890625) (52236392244625980697702558310459354167474109761) := rfl
  have hBridge3 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt4 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge8 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge10 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge9.trans hBridge8
  have hInt11 : (52236392244625980697702558310459354167474109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11938774835805729695735335279000880018144619499021727435218047842071009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26404917222237009384267552678072881937890625 : Int) * (5138571515726623550625 : Int) * (11938774835805729695735335279000880018144619499021727435218047842071009 : Int) = (135683555513306455706766003294385210361923309866783391660400390625 : Int) * 52236392244625980697702558310459354167474109761 * 228552821563475738897569 := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogP2 * (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (135683555513306455706766003294385210361923309866783391660400390625) (11938774835805729695735335279000880018144619499021727435218047842071009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11938774835805729695735335279000880018144619499021727435218047842071009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11938774835805729695735335279000880018144619499021727435218047842071009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135683555513306455706766003294385210361923309866783391660400390625 : Int) * 11938774835805729695735335279000880018144619499021727435218047842071009 = (135683555513306455706766003294385210361923309866783391660400390625 : Int) * 11938774835805729695735335279000880018144619499021727435218047842071009 := rfl
  have hBridge19 : (q11EdgeS003G023082F02LogP2 * (q11EdgeS003G023082F02LogY ^ 2)) = q11EdgeS003G023082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 2 q11EdgeS003G023082F02LogP2 q11EdgeS003G023082F02LogP3 q11EdgeS003G023082F02LogP2_exact hBridge19
theorem q11EdgeS003G023082F02LogP4_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F02LogP4 := by
  have hBridge1 : q11EdgeS003G023082F02LogP4 = N3.frac (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625) (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121) := rfl
  have hBridge2 : q11EdgeS003G023082F02LogP3 = N3.frac (135683555513306455706766003294385210361923309866783391660400390625) (11938774835805729695735335279000880018144619499021727435218047842071009) := rfl
  have hBridge3 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt4 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge8 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge10 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge9.trans hBridge8
  have hInt11 : (11938774835805729695735335279000880018144619499021727435218047842071009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135683555513306455706766003294385210361923309866783391660400390625 : Int) * (5138571515726623550625 : Int) * (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 : Int) = (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625 : Int) * 11938774835805729695735335279000880018144619499021727435218047842071009 * 228552821563475738897569 := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogP3 * (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625) (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625 : Int) * 2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 = (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625 : Int) * 2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 := rfl
  have hBridge19 : (q11EdgeS003G023082F02LogP3 * (q11EdgeS003G023082F02LogY ^ 2)) = q11EdgeS003G023082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 3 q11EdgeS003G023082F02LogP3 q11EdgeS003G023082F02LogP4 q11EdgeS003G023082F02LogP3_exact hBridge19
theorem q11EdgeS003G023082F02LogP5_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F02LogP5 := by
  have hBridge1 : q11EdgeS003G023082F02LogP5 = N3.frac (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625) (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849) := rfl
  have hBridge2 : q11EdgeS003G023082F02LogP4 = N3.frac (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625) (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121) := rfl
  have hBridge3 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt4 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge8 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge10 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge9.trans hBridge8
  have hInt11 : (2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (697219653513188623628900008578308608552868589375639837780576244556558192920074462890625 : Int) * (5138571515726623550625 : Int) * (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 : Int) = (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625 : Int) * 2728640674734421302061119102928769685913409894384056285558685708130061160297886228239475477121 * 228552821563475738897569 := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogP4 * (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625) (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625 : Int) * 623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 = (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625 : Int) * 623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 := rfl
  have hBridge19 : (q11EdgeS003G023082F02LogP4 * (q11EdgeS003G023082F02LogY ^ 2)) = q11EdgeS003G023082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 4 q11EdgeS003G023082F02LogP4 q11EdgeS003G023082F02LogP5 q11EdgeS003G023082F02LogP4_exact hBridge19
theorem q11EdgeS003G023082F02LogP6_exact : (q11EdgeS003G023082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F02LogP6 := by
  have hBridge1 : q11EdgeS003G023082F02LogP6 = N3.frac (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625) (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081) := rfl
  have hBridge2 : q11EdgeS003G023082F02LogP5 = N3.frac (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625) (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849) := rfl
  have hBridge3 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hInt4 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge8 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge10 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge9.trans hBridge8
  have hInt11 : (623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3582713051747656958402806887830340359385319464407583122759652481373325067057183949457708428611850738525390625 : Int) * (5138571515726623550625 : Int) * (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 : Int) = (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625 : Int) * 623638525243418234770501164353869475073176865389547844037390756076630300959877882445760591741013837539335354822018849 * 228552821563475738897569 := rfl
  have hBridge15 : (q11EdgeS003G023082F02LogP5 * (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625) (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625 : Int) * 142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 = (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625 : Int) * 142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 := rfl
  have hBridge19 : (q11EdgeS003G023082F02LogP5 * (q11EdgeS003G023082F02LogY ^ 2)) = q11EdgeS003G023082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02LogY ^ 2) 5 q11EdgeS003G023082F02LogP5 q11EdgeS003G023082F02LogP6 q11EdgeS003G023082F02LogP5_exact hBridge19
def q11EdgeS003G023082F02LogPositive : QI := ⟨((3478382488143 : Rat) / 1099511627776), ((434797811029 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082F02LogPositive_exact : logPos q11EdgeS003G023082F02LogArgument q11EdgeS003G023082F02LogK = q11EdgeS003G023082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082F02LogArgument q11EdgeS003G023082F02LogK q11EdgeS003G023082F02LogDown q11EdgeS003G023082F02LogUp q11EdgeS003G023082F02LogY q11EdgeS003G023082F02LogH0 q11EdgeS003G023082F02LogP6 q11EdgeS003G023082F02LogPositive
    q11EdgeS003G023082F02LogDown_exact q11EdgeS003G023082F02LogUp_exact q11EdgeS003G023082F02LogY_exact q11EdgeS003G023082F02LogH0_exact q11EdgeS003G023082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02LogDown = N3.frac (203194076719) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G023082F02LogUp = N3.frac (812776306877) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082F02LogY = N3.frac (-71683830225) (478071983663) := rfl
  have hBridge7 : q11EdgeS003G023082F02LogH0 = N3.frac (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964) (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339) := rfl
  have hBridge8 : q11EdgeS003G023082F02LogP6 = N3.frac (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625) (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (203194076719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203194076718 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (478071983663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478071983662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-71683830225 : Int) * 1 < (0 : Int) * 478071983663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71683830224 rfl
  have hBridge16 : q11EdgeS003G023082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082F02LogY) = N3.frac (71683830225) (478071983663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-71683830225) (478071983663))
  have hInt18 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-71683830225 : Int) * (6912140136147848270240684592738184512873277156602258051013720072639246174783813146849277693340061701061160239634792964 : Int) * (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) = (-495488680011030740902993154233617286495532326633247003980506898832746390465183537696866615833268596169892912959500814834400536900 : Int) * 478071983663 * 6860023777677600582475512807892564225804945519285026284411298316842933310558656706903366509151152212932688903042207339 := rfl
  have hBridge22 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0) = N3.frac (-495488680011030740902993154233617286495532326633247003980506898832746390465183537696866615833268596169892912959500814834400536900) (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-495488680011030740902993154233617286495532326633247003980506898832746390465183537696866615833268596169892912959500814834400536900 : Int) * (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) = (-990977360022061481805986308467234572991064653266494007961013797665492780930367075393733231666537192339785825919001629668801073800 : Int) * 1 * 3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) = N3.frac (-990977360022061481805986308467234572991064653266494007961013797665492780930367075393733231666537192339785825919001629668801073800) (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68141676853498742711493263126075996027622324083181402029567625163992937906187064744065668011038340972849108199747110615234941793780675541336590562990703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71683830225 : Int) * (18410027236732514692971615230489922593293753523518662356335259792918480204922087455185987449708987838092217693452894687652587890625 : Int) * (68141676853498742711493263126075996027622324083181402029567625163992937906187064744065668011038340972849108199747110615234941793780675541336590562990703 : Int) = (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * 478071983663 * 142534344580068128056163655641036576572643609227187632771072101576745472157913124775959243536296839441194159353687503088295653682430198278081 := rfl
  have hBridge32 : ((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) = N3.frac (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625) (68141676853498742711493263126075996027622324083181402029567625163992937906187064744065668011038340972849108199747110615234941793780675541336590562990703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (478071983663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-71683830225 : Int) * (-71683830225 : Int) * (228552821563475738897569 : Int) = (5138571515726623550625 : Int) * 478071983663 * 478071983663 := rfl
  have hBridge37 : (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) = N3.frac (5138571515726623550625) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082F02LogY ^ 2) = (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogY) := pow_two q11EdgeS003G023082F02LogY
  have hBridge39 : (q11EdgeS003G023082F02LogY ^ 2) = N3.frac (5138571515726623550625) (228552821563475738897569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 228552821563475738897569 - (5138571515726623550625 : Int) * 1) * (228552821563475738897569 : Int) = (223414250047749115346944 : Int) * 1 * 228552821563475738897569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2)) = N3.frac (223414250047749115346944) (228552821563475738897569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (68141676853498742711493263126075996027622324083181402029567625163992937906187064744065668011038340972849108199747110615234941793780675541336590562990703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (228552821563475738897569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (66609642038448385642660044191697567332221501229909155422768275855810016639817484117278283389313869478956195184330028277408310663605259521821113034211328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (223414250047749115346944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * 228552821563475738897569 * (66609642038448385642660044191697567332221501229909155422768275855810016639817484117278283389313869478956195184330028277408310663605259521821113034211328 : Int) = (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * 68141676853498742711493263126075996027622324083181402029567625163992937906187064744065668011038340972849108199747110615234941793780675541336590562990703 * (223414250047749115346944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))) = N3.frac (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625) (66609642038448385642660044191697567332221501229909155422768275855810016639817484117278283389313869478956195184330028277408310663605259521821113034211328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (66609642038448385642660044191697567332221501229909155422768275855810016639817484117278283389313869478956195184330028277408310663605259521821113034211328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * (33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 : Int) = (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * 1 * 66609642038448385642660044191697567332221501229909155422768275855810016639817484117278283389313869478956195184330028277408310663605259521821113034211328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2)))) = N3.frac (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625) (33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G023082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G023082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((812776306877 : Int) * 274877906944 - (203194076719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G023082F02LogUp - q11EdgeS003G023082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (812776306876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (203194076719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (812776306876 : Int) = (1 : Int) * 1099511627776 * (203194076719 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082F02LogUp - q11EdgeS003G023082F02LogDown) / q11EdgeS003G023082F02LogDown) = N3.frac (1) (812776306876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-990977360022061481805986308467234572991064653266494007961013797665492780930367075393733231666537192339785825919001629668801073800 : Int) * 33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 - (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * 3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757) * (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) = (-110699231866330284776369425158768452123187371089074813018048385677136827863602496774698737648966685765217869825490786520115394060122790549874090434780475 : Int) * 3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 * 33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) = N3.frac (-110699231866330284776369425158768452123187371089074813018048385677136827863602496774698737648966685765217869825490786520115394060122790549874090434780475) (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-110699231866330284776369425158768452123187371089074813018048385677136827863602496774698737648966685765217869825490786520115394060122790549874090434780475 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304) * (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 : Int) = (110529291296268143617143156902801098034453855379015284072582381946865188450606314448505584731914799378387593208501694128342606172901930102617771747613593438558142518709 : Int) * 366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogK : Rat) * L2.lo)) = N3.frac (110529291296268143617143156902801098034453855379015284072582381946865188450606314448505584731914799378387593208501694128342606172901930102617771747613593438558142518709) (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-990977360022061481805986308467234572991064653266494007961013797665492780930367075393733231666537192339785825919001629668801073800 : Int) * 33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 + (1319701266875559466988295266926463854751061151132907336970635216176836992274658126490154620143919809842392321031218396824492514133453369140625 : Int) * 3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757) * (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) = (-110699231837296856905107116885025956250805166284551467693124424263782853107712082944656258866183284122051634008958155457428589329983955238938116313686725 : Int) * 3279585175369677409746272643192361222018200157320236137281603800502354211382396634585931613082610980738782746573855537969866702757 * 33304821019224192821330022095848783666110750614954577711384137927905008319908742058639141694656934739478097592165014138704155331802629760910556517105664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) = N3.frac (-110699231837296856905107116885025956250805166284551467693124424263782853107712082944656258866183284122051634008958155457428589329983955238938116313686725) (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (812776306876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-110699231837296856905107116885025956250805166284551467693124424263782853107712082944656258866183284122051634008958155457428589329983955238938116313686725 : Int) * 812776306876 + (1 : Int) * 366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304) * (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) = (-110699231836846114150782022831108188805672024893012691219765305249106953758413301513971610402322578881095399131884121607336308831289265199839854936564421 : Int) * 366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 * 812776306876 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogUp - q11EdgeS003G023082F02LogDown) / q11EdgeS003G023082F02LogDown)) = N3.frac (-110699231836846114150782022831108188805672024893012691219765305249106953758413301513971610402322578881095399131884121607336308831289265199839854936564421) (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-110699231836846114150782022831108188805672024893012691219765305249106953758413301513971610402322578881095399131884121607336308831289265199839854936564421 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304) * (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 : Int) = (110529291299079973243934077874072383465618453597106657983478604224683141167368411125023252760196877901770507130507614187875761671063494083451108009502593247522879515211 : Int) * 366353031211466121034630243054336620327218256764500354825225517206955091518996162645030558641226282134259073513815155525745708649828927370016121688162304 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogUp - q11EdgeS003G023082F02LogDown) / q11EdgeS003G023082F02LogDown)) + ((q11EdgeS003G023082F02LogK : Rat) * L2.hi)) = N3.frac (110529291299079973243934077874072383465618453597106657983478604224683141167368411125023252760196877901770507130507614187875761671063494083451108009502593247522879515211) (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3478382488143 : Int) * 34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 ≤ (110529291296268143617143156902801098034453855379015284072582381946865188450606314448505584731914799378387593208501694128342606172901930102617771747613593438558142518709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14283696546114204929756687436351733044508742454771910636513747003344630908494877839636480501382158500021380683450483239911648498605833582907651186536323164729124061184 rfl
  have hInt115 : (110529291296268143617143156902801098034453855379015284072582381946865188450606314448505584731914799378387593208501694128342606172901930102617771747613593438558142518709 : Int) * 1099511627776 < ((3478382488143 : Int)+1) * 34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20654451114281047396696544666455943302004839466281055941514504378239068462747279395035165487199144346339691238261930121232008103283674413653029363863676835270875938815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogK : Rat) * L2.lo))) = N3.frac (3478382488143) 1099511627776 := root129_rdn_cert (3478382488143 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3478382488232 : Int)-1) * 34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 < (110529291299079973243934077874072383465618453597106657983478604224683141167368411125023252760196877901770507130507614187875761671063494083451108009502593247522879515211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31366072413000096542538238896977600709989114075875391462759314426873483175805930188552195639625672551068523338588735884615255536361148159908975334707335572372362100735 rfl
  have hInt119 : (110529291299079973243934077874072383465618453597106657983478604224683141167368411125023252760196877901770507130507614187875761671063494083451108009502593247522879515211 : Int) * 1099511627776 ≤ (3478382488232 : Int) * 34938147660395252326453232102807676346513581921052966578028251381583699371242157234671645988581302846361071921712413361143656601889507996560680550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3572075247395155783914993205830075636524467845177575115268936954710216195436227046119450348955630295292548583123677476528401065528359836651705215692664427627637899264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogUp - q11EdgeS003G023082F02LogDown) / q11EdgeS003G023082F02LogDown)) + ((q11EdgeS003G023082F02LogK : Rat) * L2.hi))) = N3.frac (3478382488232) 1099511627776 := root129_rup_cert (3478382488232 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082F02LogPositive.lo = N3.frac (3478382488143) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G023082F02LogPositive.hi = N3.frac (434797811029) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3478382488143 : Int) * 1099511627776 = (3478382488143 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogK : Rat) * L2.lo))) = q11EdgeS003G023082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3478382488232 : Int) * 137438953472 = (434797811029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082F02LogY * q11EdgeS003G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082F02LogY) * q11EdgeS003G023082F02LogP6) / ((1 : Rat) - (q11EdgeS003G023082F02LogY ^ 2))))) + ((q11EdgeS003G023082F02LogUp - q11EdgeS003G023082F02LogDown) / q11EdgeS003G023082F02LogDown)) + ((q11EdgeS003G023082F02LogK : Rat) * L2.hi))) = q11EdgeS003G023082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082F02LogValue : QI := ⟨((3478382488143 : Rat) / 1099511627776), ((434797811029 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082F02LogValue_exact : logI q11EdgeS003G023082F02LogArgument = q11EdgeS003G023082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082F02LogArgument q11EdgeS003G023082F02LogK q11EdgeS003G023082F02LogPositive q11EdgeS003G023082F02LogValue q11EdgeS003G023082F02LogK_exact q11EdgeS003G023082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02LogArgument = N3.frac (617124545313342108172136469886107146710083161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (617124545313342108172136469886107146710083161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617124545313342108172136469886107146710083160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F02LogPositive.lo = N3.frac (3478382488143) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G023082F02LogPositive.hi = N3.frac (434797811029) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G023082F02LogValue.lo = N3.frac (3478382488143) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G023082F02LogValue.hi = N3.frac (434797811029) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3478382488143 : Int) * 1099511627776 = (3478382488143 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G023082F02LogPositive.lo = q11EdgeS003G023082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (434797811029 : Int) * 137438953472 = (434797811029 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G023082F02LogPositive.hi = q11EdgeS003G023082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082F02AtanMagnitude : Rat := ((24785085497882002056869 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082F02AtanReduced : Rat := ((1680500573050000000000 : Rat) / 24785085497882002056869)
def q11EdgeS003G023082F02AtanRatio : Rat := ((1680500573050000000000 : Rat) / 24785085497882002056869)
def q11EdgeS003G023082F02AtanDown : Rat := ((37275036245 : Rat) / 549755813888)
def q11EdgeS003G023082F02AtanUp : Rat := ((74550072491 : Rat) / 1099511627776)
def q11EdgeS003G023082F02AtanIndex : Nat := 0
theorem q11EdgeS003G023082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082F02AtanArgument = q11EdgeS003G023082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082F02AtanArgument = N3.frac (24785085497882002056869) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (24785085497882002056869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24785085497882002056869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082F02AtanMagnitude = N3.frac (24785085497882002056869) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24785085497882002056869 : Int) * 1680500573050000000000 = (24785085497882002056869 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082F02AtanArgument = q11EdgeS003G023082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082F02AtanMagnitude = q11EdgeS003G023082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G023082F02AtanMagnitude = N3.frac (24785085497882002056869) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (24785085497882002056869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23104584924832002056868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (24785085497882002056869 : Int) = (1680500573050000000000 : Int) * 1 * (24785085497882002056869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082F02AtanMagnitude) = N3.frac (1680500573050000000000) (24785085497882002056869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082F02AtanReduced = N3.frac (1680500573050000000000) (24785085497882002056869) := rfl
  have hInt14 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 24785085497882002056869 = (1680500573050000000000 : Int) * 24785085497882002056869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082F02AtanMagnitude) = q11EdgeS003G023082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082F02AtanIndex_exact : atIdx q11EdgeS003G023082F02AtanReduced = q11EdgeS003G023082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G023082F02AtanReduced = N3.frac (1680500573050000000000) (24785085497882002056869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24785085497882002056869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24785085497882002056868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1680500573050000000000 : Int) * 8 < (1 : Int) * 24785085497882002056869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11341080913482002056868 rfl
  have hBridge13 : q11EdgeS003G023082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G023082F02AtanIndex]
theorem q11EdgeS003G023082F02AtanRatio_exact : (q11EdgeS003G023082F02AtanReduced - (q11EdgeS003G023082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082F02AtanReduced * ((q11EdgeS003G023082F02AtanIndex : Rat) / 4)) = q11EdgeS003G023082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G023082F02AtanReduced = N3.frac (1680500573050000000000) (24785085497882002056869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G023082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G023082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G023082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 1 - (0 : Int) * 24785085497882002056869) * (24785085497882002056869 : Int) = (1680500573050000000000 : Int) * 24785085497882002056869 * 1 := rfl
  have hBridge16 : (q11EdgeS003G023082F02AtanReduced - ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1680500573050000000000) (24785085497882002056869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24785085497882002056869 * 1 := rfl
  have hBridge22 : (q11EdgeS003G023082F02AtanReduced * ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082F02AtanReduced * ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1680500573050000000000 : Int) * 1 * (24785085497882002056869 : Int) = (1680500573050000000000 : Int) * 24785085497882002056869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F02AtanReduced - ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F02AtanReduced * ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1680500573050000000000) (24785085497882002056869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082F02AtanRatio = N3.frac (1680500573050000000000) (24785085497882002056869) := rfl
  have hInt35 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24785085497882002056869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1680500573050000000000 : Int) * 24785085497882002056869 = (1680500573050000000000 : Int) * 24785085497882002056869 := rfl
  have hBridge38 : ((q11EdgeS003G023082F02AtanReduced - ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082F02AtanReduced * ((q11EdgeS003G023082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082F02AtanDown_exact : rdn q11EdgeS003G023082F02AtanRatio = q11EdgeS003G023082F02AtanDown := by
  have hBridge1 : q11EdgeS003G023082F02AtanRatio = N3.frac (1680500573050000000000) (24785085497882002056869) := rfl
  have hInt2 : 0 < (24785085497882002056869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74550072490 : Int) * 24785085497882002056869 ≤ (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14755302230886947566190 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 < ((74550072490 : Int)+1) * 24785085497882002056869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10029783266995054490678 rfl
  have hBridge5 : (rdn q11EdgeS003G023082F02AtanRatio) = N3.frac (74550072490) 1099511627776 := root129_rdn_cert (74550072490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74550072490 : Int) * 549755813888 = (37275036245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082F02AtanRatio) = q11EdgeS003G023082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082F02AtanUp_exact : rup q11EdgeS003G023082F02AtanRatio = q11EdgeS003G023082F02AtanUp := by
  have hBridge1 : q11EdgeS003G023082F02AtanRatio = N3.frac (1680500573050000000000) (24785085497882002056869) := rfl
  have hInt2 : 0 < (24785085497882002056869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74550072491 : Int)-1) * 24785085497882002056869 < (1680500573050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14755302230886947566189 rfl
  have hInt4 : (1680500573050000000000 : Int) * 1099511627776 ≤ (74550072491 : Int) * 24785085497882002056869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10029783266995054490679 rfl
  have hBridge5 : (rup q11EdgeS003G023082F02AtanRatio) = N3.frac (74550072491) 1099511627776 := root129_rup_cert (74550072491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082F02AtanUp = N3.frac (74550072491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74550072491 : Int) * 1099511627776 = (74550072491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082F02AtanRatio) = q11EdgeS003G023082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082F02AtanH0 : Rat := ((1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G023082F02AtanH1 : Rat := ((1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G023082F02AtanH2 : Rat := ((19069041371639874124874384442972380978756949185273758324006743649562418637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G023082F02AtanH3 : Rat := ((9010828474435191294066618373293037409712744701839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G023082F02AtanH4 : Rat := ((3312041148996635657141759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G023082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082F02AtanP1 : Rat := ((1389428327066063700025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G023082F02AtanP2 : Rat := ((1930511076053600481406695628810993185000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G023082F02AtanP3 : Rat := ((2682306774783660583830644737161918790292068088900575619437515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G023082F02AtanP4 : Rat := ((3726873014765630422071988955567843632223581978946480120614058675652457966481250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G023082F02AtanP5 : Rat := ((5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G023082F02AtanP6 : Rat := ((7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G023082F02AtanH6_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 6 0 = q11EdgeS003G023082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082F02AtanH5_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 5 1 = q11EdgeS003G023082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1389428327066063700025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH6)) = q11EdgeS003G023082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F02AtanDown ^ 2) 5 0 q11EdgeS003G023082F02AtanH6 q11EdgeS003G023082F02AtanH5 q11EdgeS003G023082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_279ccd51ea29da4d : q11EdgeS003G023082F02AtanH4 = N3.frac (3312041148996635657141759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanH4_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 4 2 = q11EdgeS003G023082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH4 = N3.frac (3312041148996635657141759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_279ccd51ea29da4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1389428327066063700025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1389428327066063700025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH5) = N3.frac (-1389428327066063700025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1389428327066063700025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312041148996635657141759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH5)) = N3.frac (3312041148996635657141759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312041148996635657141759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312041148996635657141759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH5)) = q11EdgeS003G023082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F02AtanDown ^ 2) 4 1 q11EdgeS003G023082F02AtanH5 q11EdgeS003G023082F02AtanH4 q11EdgeS003G023082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96f02ddf062b3336 : q11EdgeS003G023082F02AtanH3 = N3.frac (9010828474435191294066618373293037409712744701839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanH3_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 3 3 = q11EdgeS003G023082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH3 = N3.frac (9010828474435191294066618373293037409712744701839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_96f02ddf062b3336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F02AtanH4 = N3.frac (3312041148996635657141759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_279ccd51ea29da4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1389428327066063700025 : Int) * (3312041148996635657141759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4601843792824358902668789876994824915476843975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH4) = N3.frac (-4601843792824358902668789876994824915476843975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4601843792824358902668789876994824915476843975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9010828474435191294066618373293037409712744701839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH4)) = N3.frac (9010828474435191294066618373293037409712744701839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9010828474435191294066618373293037409712744701839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9010828474435191294066618373293037409712744701839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH4)) = q11EdgeS003G023082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F02AtanDown ^ 2) 3 2 q11EdgeS003G023082F02AtanH4 q11EdgeS003G023082F02AtanH3 q11EdgeS003G023082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acb6b322470b92eb : q11EdgeS003G023082F02AtanH2 = N3.frac (19069041371639874124874384442972380978756949185273758324006743649562418637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanH2_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 2 4 = q11EdgeS003G023082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH2 = N3.frac (19069041371639874124874384442972380978756949185273758324006743649562418637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_acb6b322470b92eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F02AtanH3 = N3.frac (9010828474435191294066618373293037409712744701839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_96f02ddf062b3336
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1389428327066063700025 : Int) * (9010828474435191294066618373293037409712744701839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12519900332713738778951761451906715087504977116510641380754699761845975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH3) = N3.frac (-12519900332713738778951761451906715087504977116510641380754699761845975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12519900332713738778951761451906715087504977116510641380754699761845975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19069041371639874124874384442972380978756949185273758324006743649562418637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH3)) = N3.frac (19069041371639874124874384442972380978756949185273758324006743649562418637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19069041371639874124874384442972380978756949185273758324006743649562418637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19069041371639874124874384442972380978756949185273758324006743649562418637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH3)) = q11EdgeS003G023082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F02AtanDown ^ 2) 2 3 q11EdgeS003G023082F02AtanH3 q11EdgeS003G023082F02AtanH2 q11EdgeS003G023082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5e6d3badefc7e6f : q11EdgeS003G023082F02AtanH1 = N3.frac (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanH1_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 1 5 = q11EdgeS003G023082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH1 = N3.frac (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5e6d3badefc7e6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F02AtanH2 = N3.frac (19069041371639874124874384442972380978756949185273758324006743649562418637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_acb6b322470b92eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1389428327066063700025 : Int) * (19069041371639874124874384442972380978756949185273758324006743649562418637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5299013250350229396151027249653680587033588908491909210697421496630182775484459129269647473185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH2) = N3.frac (-5299013250350229396151027249653680587033588908491909210697421496630182775484459129269647473185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5299013250350229396151027249653680587033588908491909210697421496630182775484459129269647473185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH2)) = N3.frac (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH2)) = q11EdgeS003G023082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F02AtanDown ^ 2) 1 4 q11EdgeS003G023082F02AtanH2 q11EdgeS003G023082F02AtanH1 q11EdgeS003G023082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46006d65f90bf459 : q11EdgeS003G023082F02AtanH0 = N3.frac (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanH0_exact : hsum (-q11EdgeS003G023082F02AtanDown ^ 2) 0 6 = q11EdgeS003G023082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge8 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (-1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082F02AtanH0 = N3.frac (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46006d65f90bf459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082F02AtanH1 = N3.frac (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5e6d3badefc7e6f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1389428327066063700025 : Int) * (1922095538693908477764981840426778110324000569936768988671203404311700897909390412180512548160991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2670613988788621764439780567699429418583224626891972560925143838814808170164849117702819089614737138924513074830724775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH1) = N3.frac (-2670613988788621764439780567699429418583224626891972560925143838814808170164849117702819089614737138924513074830724775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2670613988788621764439780567699429418583224626891972560925143838814808170164849117702819089614737138924513074830724775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH1)) = N3.frac (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082F02AtanDown ^ 2)) * q11EdgeS003G023082F02AtanH1)) = q11EdgeS003G023082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082F02AtanDown ^ 2) 0 5 q11EdgeS003G023082F02AtanH1 q11EdgeS003G023082F02AtanH0 q11EdgeS003G023082F02AtanH1_exact hBridge33
theorem q11EdgeS003G023082F02AtanP0_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e4f8dafc9e2c2c4 : q11EdgeS003G023082F02AtanP1 = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanP1_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP1 = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e4f8dafc9e2c2c4
  have hBridge2 : q11EdgeS003G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge10 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1389428327066063700025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02AtanP0 * (q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1389428327066063700025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1389428327066063700025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F02AtanP0 * (q11EdgeS003G023082F02AtanDown ^ 2)) = q11EdgeS003G023082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02AtanDown ^ 2) 0 q11EdgeS003G023082F02AtanP0 q11EdgeS003G023082F02AtanP1 q11EdgeS003G023082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c0969f8c1e29b81 : q11EdgeS003G023082F02AtanP2 = N3.frac (1930511076053600481406695628810993185000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanP2_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP2 = N3.frac (1930511076053600481406695628810993185000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c0969f8c1e29b81
  have hBridge2 : q11EdgeS003G023082F02AtanP1 = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e4f8dafc9e2c2c4
  have hBridge3 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge10 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1389428327066063700025 : Int) * (1389428327066063700025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1930511076053600481406695628810993185000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02AtanP1 * (q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (1930511076053600481406695628810993185000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1930511076053600481406695628810993185000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1930511076053600481406695628810993185000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F02AtanP1 * (q11EdgeS003G023082F02AtanDown ^ 2)) = q11EdgeS003G023082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02AtanDown ^ 2) 1 q11EdgeS003G023082F02AtanP1 q11EdgeS003G023082F02AtanP2 q11EdgeS003G023082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8ade8ef4ed8d72dd : q11EdgeS003G023082F02AtanP3 = N3.frac (2682306774783660583830644737161918790292068088900575619437515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanP3_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP3 = N3.frac (2682306774783660583830644737161918790292068088900575619437515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ade8ef4ed8d72dd
  have hBridge2 : q11EdgeS003G023082F02AtanP2 = N3.frac (1930511076053600481406695628810993185000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c0969f8c1e29b81
  have hBridge3 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge10 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1930511076053600481406695628810993185000625 : Int) * (1389428327066063700025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2682306774783660583830644737161918790292068088900575619437515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02AtanP2 * (q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (2682306774783660583830644737161918790292068088900575619437515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2682306774783660583830644737161918790292068088900575619437515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2682306774783660583830644737161918790292068088900575619437515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F02AtanP2 * (q11EdgeS003G023082F02AtanDown ^ 2)) = q11EdgeS003G023082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02AtanDown ^ 2) 2 q11EdgeS003G023082F02AtanP2 q11EdgeS003G023082F02AtanP3 q11EdgeS003G023082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1d14e77cfba783da : q11EdgeS003G023082F02AtanP4 = N3.frac (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanP4_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP4 = N3.frac (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d14e77cfba783da
  have hBridge2 : q11EdgeS003G023082F02AtanP3 = N3.frac (2682306774783660583830644737161918790292068088900575619437515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ade8ef4ed8d72dd
  have hBridge3 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge10 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2682306774783660583830644737161918790292068088900575619437515625 : Int) * (1389428327066063700025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02AtanP3 * (q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F02AtanP3 * (q11EdgeS003G023082F02AtanDown ^ 2)) = q11EdgeS003G023082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02AtanDown ^ 2) 3 q11EdgeS003G023082F02AtanP3 q11EdgeS003G023082F02AtanP4 q11EdgeS003G023082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7d781b9cd7ee6a1 : q11EdgeS003G023082F02AtanP5 = N3.frac (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanP5_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP5 = N3.frac (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7d781b9cd7ee6a1
  have hBridge2 : q11EdgeS003G023082F02AtanP4 = N3.frac (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d14e77cfba783da
  have hBridge3 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge10 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3726873014765630422071988955567843632223581978946480120614058675652457966481250390625 : Int) * (1389428327066063700025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02AtanP4 * (q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F02AtanP4 * (q11EdgeS003G023082F02AtanDown ^ 2)) = q11EdgeS003G023082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02AtanDown ^ 2) 4 q11EdgeS003G023082F02AtanP4 q11EdgeS003G023082F02AtanP5 q11EdgeS003G023082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a014fbbb7e492ce : q11EdgeS003G023082F02AtanP6 = N3.frac (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanP6_exact : (q11EdgeS003G023082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G023082F02AtanP6 = N3.frac (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a014fbbb7e492ce
  have hBridge2 : q11EdgeS003G023082F02AtanP5 = N3.frac (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7d781b9cd7ee6a1
  have hBridge3 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37275036245 : Int) * (37275036245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1389428327066063700025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082F02AtanDown ^ 2) = (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanDown) := pow_two q11EdgeS003G023082F02AtanDown
  have hBridge10 : (q11EdgeS003G023082F02AtanDown ^ 2) = N3.frac (1389428327066063700025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5178222938093467195318531491980884330233761874210282240111665886609503296951918561365729064968164072265625 : Int) * (1389428327066063700025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082F02AtanP5 * (q11EdgeS003G023082F02AtanDown ^ 2)) = N3.frac (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082F02AtanP5 * (q11EdgeS003G023082F02AtanDown ^ 2)) = q11EdgeS003G023082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082F02AtanDown ^ 2) 5 q11EdgeS003G023082F02AtanP5 q11EdgeS003G023082F02AtanP6 q11EdgeS003G023082F02AtanP5_exact hBridge19
def q11EdgeS003G023082F02AtanSeries : QI := ⟨((255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Rat) / (9009 * 2 ^ 507)), ((255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G023082F02AtanShifted : QI := ⟨((255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Rat) / (9009 * 2 ^ 507)), ((255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G023082F02AtanPositive : QI := ⟨((541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G023082F02AtanValue : QI := ⟨((826336340473 : Rat) / 549755813888), ((413168170237 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_66c6fa75f279ec62 : q11EdgeS003G023082F02AtanSeries.lo = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a862497c31f8473c : q11EdgeS003G023082F02AtanSeries.hi = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanSeries_exact : atser q11EdgeS003G023082F02AtanRatio = q11EdgeS003G023082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082F02AtanRatio q11EdgeS003G023082F02AtanDown q11EdgeS003G023082F02AtanUp q11EdgeS003G023082F02AtanH0 q11EdgeS003G023082F02AtanP6 q11EdgeS003G023082F02AtanSeries
    q11EdgeS003G023082F02AtanDown_exact q11EdgeS003G023082F02AtanUp_exact q11EdgeS003G023082F02AtanH0_exact q11EdgeS003G023082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02AtanDown = N3.frac (37275036245) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G023082F02AtanUp = N3.frac (74550072491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082F02AtanH0 = N3.frac (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46006d65f90bf459
  have hBridge7 : q11EdgeS003G023082F02AtanP6 = N3.frac (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a014fbbb7e492ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37275036245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37275036245 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (37275036245 : Int) * (1744887164833699320258560205953870130064313371496791518055917565226291443839279435919742717847041041362131051551257178457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (65040732312611431560069694448445173896170145103581053736742899180542165196042522928591564718823263182775979117013074802301108173965 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanH0) = N3.frac (65040732312611431560069694448445173896170145103581053736742899180542165196042522928591564718823263182775979117013074802301108173965) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37275036245 : Int) * (7194769634050323261665590405203515579746952115227163181661274095696135985820884296282711814560285594453014970804513672119140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) = N3.frac (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) / (13 : Rat)) = N3.frac (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((65040732312611431560069694448445173896170145103581053736742899180542165196042522928591564718823263182775979117013074802301108173965 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanH0) - ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) / (13 : Rat))) = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((65040732312611431560069694448445173896170145103581053736742899180542165196042522928591564718823263182775979117013074802301108173965 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (268185298883651185732551501423285279836489828023371924004953511229953067377922268221889401654624364270787503986265863937839012755126953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (255545617012918465143504615278332340245114518572432084459341361134648930960900240450450210510625023791584461963166036857796453265744660970499856070474216105 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanH0) + ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) / (13 : Rat))) = N3.frac (255545617012918465143504615278332340245114518572432084459341361134648930960900240450450210510625023791584461963166036857796453265744660970499856070474216105) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74550072491 : Int) * 549755813888 - (37275036245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G023082F02AtanUp - q11EdgeS003G023082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((255545617012918465143504615278332340245114518572432084459341361134648930960900240450450210510625023791584461963166036857796453265744660970499856070474216105 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanH0) + ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F02AtanUp - q11EdgeS003G023082F02AtanDown)) = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082F02AtanSeries.lo = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66c6fa75f279ec62
  have hBridge52 : q11EdgeS003G023082F02AtanSeries.hi = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a862497c31f8473c
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanH0) - ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) / (13 : Rat))) = q11EdgeS003G023082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanH0) + ((q11EdgeS003G023082F02AtanDown * q11EdgeS003G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G023082F02AtanUp - q11EdgeS003G023082F02AtanDown)) = q11EdgeS003G023082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1ff60f71e7a1891 : q11EdgeS003G023082F02AtanShifted.lo = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc26c9c0fc2d6123 : q11EdgeS003G023082F02AtanShifted.hi = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanShifted_exact : atanS q11EdgeS003G023082F02AtanReduced = q11EdgeS003G023082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082F02AtanReduced q11EdgeS003G023082F02AtanRatio q11EdgeS003G023082F02AtanIndex q11EdgeS003G023082F02AtanSeries q11EdgeS003G023082F02AtanShifted
    q11EdgeS003G023082F02AtanIndex_exact q11EdgeS003G023082F02AtanRatio_exact q11EdgeS003G023082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02AtanSeries.lo = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66c6fa75f279ec62
  have hBridge5 : q11EdgeS003G023082F02AtanSeries.hi = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a862497c31f8473c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G023082F02AtanSeries.lo) = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G023082F02AtanSeries.hi) = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G023082F02AtanShifted.lo = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1ff60f71e7a1891
  have hBridge17 : q11EdgeS003G023082F02AtanShifted.hi = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc26c9c0fc2d6123
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G023082F02AtanSeries.lo) = q11EdgeS003G023082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G023082F02AtanSeries.hi) = q11EdgeS003G023082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G023082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17a93c04b6d8aa9c : q11EdgeS003G023082F02AtanPositive.lo = N3.frac (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b646fef7811bbe6 : q11EdgeS003G023082F02AtanPositive.hi = N3.frac (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082F02AtanPositive_exact : atanP q11EdgeS003G023082F02AtanMagnitude = q11EdgeS003G023082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082F02AtanMagnitude q11EdgeS003G023082F02AtanReduced q11EdgeS003G023082F02AtanShifted q11EdgeS003G023082F02AtanPositive
    q11EdgeS003G023082F02AtanReduced_exact q11EdgeS003G023082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02AtanMagnitude = N3.frac (24785085497882002056869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (24785085497882002056869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23104584924832002056868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082F02AtanShifted.lo = N3.frac (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1ff60f71e7a1891
  have hBridge24 : q11EdgeS003G023082F02AtanShifted.hi = N3.frac (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc26c9c0fc2d6123
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (255545617016351550188645823043532146085349703539288666572045062928849388120234343721327562618982425852436390572562872895695959157549481626370792125445452457 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F02AtanShifted.hi) = N3.frac (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (255545617012918093438680362537788914928733545899034231084439720741162260095333675735498824710361268252873768653797157546315928301257243125628177464517184855 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F02AtanShifted.lo) = N3.frac (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082F02AtanPositive.lo = N3.frac (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17a93c04b6d8aa9c
  have hBridge46 : q11EdgeS003G023082F02AtanPositive.hi = N3.frac (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b646fef7811bbe6
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082F02AtanShifted.hi) = q11EdgeS003G023082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082F02AtanShifted.lo) = q11EdgeS003G023082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082F02AtanValue_exact : atanI q11EdgeS003G023082F02AtanArgument = q11EdgeS003G023082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082F02AtanArgument q11EdgeS003G023082F02AtanMagnitude q11EdgeS003G023082F02AtanPositive q11EdgeS003G023082F02AtanValue
    q11EdgeS003G023082F02AtanMagnitude_exact q11EdgeS003G023082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02AtanArgument = N3.frac (24785085497882002056869) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (24785085497882002056869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24785085497882002056869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082F02AtanPositive.lo = N3.frac (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17a93c04b6d8aa9c
  have hBridge10 : q11EdgeS003G023082F02AtanPositive.hi = N3.frac (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b646fef7811bbe6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652672680946 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41565073574749415654929418737038900736186225781356588572728365505380338769320082450043214410412365449543500224492322968459832564306225400593698178427985742201263275114496 rfl
  have hInt13 : (541092478320077482593959250039101587189539441759804204201433869619306621871094634947440677642077325451674735725678207328159591674818223457131173467739102672932828850882471 : Int) * 1099511627776 < ((1652672680946 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318419984854649291705285742136006030444474518759683092682825491125211328367028953987253907925574823903146174303158906032053329840746039077158214725047214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G023082F02AtanPositive.lo) = N3.frac (1652672680946) 1099511627776 := root129_rdn_cert (1652672680946 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652672680948 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41604051629567767665468906704690598499845663645613800104509534322124036745488387395123455140631233893031110261287416503122931576528575669056009989867327210190240871350271 rfl
  have hInt17 : (541092478320404922547652548868859896563877916631118742544433324902574633847862351357538057546498118409088064400594924905379967428618382840501069321738266468962030309931097 : Int) * 1099511627776 ≤ (1652672680948 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318381006799830939694746254168354332680815080895425881151044322308467630390860649042173667195355955459658564266363812497390230828523688808695902913607872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G023082F02AtanPositive.hi) = N3.frac (1652672680948) 1099511627776 := root129_rup_cert (1652672680948 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082F02AtanValue.lo = N3.frac (826336340473) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082F02AtanValue.hi = N3.frac (413168170237) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652672680946 : Int) * 549755813888 = (826336340473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082F02AtanPositive.lo) = q11EdgeS003G023082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652672680948 : Int) * 274877906944 = (413168170237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082F02AtanPositive.hi) = q11EdgeS003G023082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082F02 : EV := ⟨⟨((3647789157767 : Rat) / 1099511627776), ((3647789157985 : Rat) / 1099511627776)⟩, ⟨((3478382488143 : Rat) / 2199023255552), ((434797811029 : Rat) / 274877906944)⟩, ⟨((826336340473 : Rat) / 549755813888), ((413168170237 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G023082F02AtU_exact : edge q11EdgeS003G023082F02U q11EdgeS003G023082Y = q11EdgeS003G023082F02 := by
  refine q11Edge082_exact q11EdgeS003G023082F02U q11EdgeS003G023082Y q11EdgeS003G023082F02LogArgument q11EdgeS003G023082F02AtanArgument q11EdgeS003G023082F02LogValue q11EdgeS003G023082F02AtanValue q11EdgeS003G023082F02
    q11EdgeS003G023082F02LogArgument_exact q11EdgeS003G023082F02AtanArgument_exact q11EdgeS003G023082F02LogValue_exact q11EdgeS003G023082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082F02U = N3.frac (24785085497882002056869) (5107705122938974405000) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (5107705122938974405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5107705122938974404999 rfl
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (24785085497882002056869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24785085497882002056869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082F02LogValue.lo = N3.frac (3478382488143) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G023082F02LogValue.hi = N3.frac (434797811029) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3478382488143 : Int) * (2199023255552 : Int) = (3478382488143 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) = N3.frac (3478382488143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (434797811029 : Int) * (274877906944 : Int) = (434797811029 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) = N3.frac (434797811029) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082F02AtanValue.lo = N3.frac (826336340473) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082F02AtanValue.hi = N3.frac (413168170237) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3478382488143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1279359232591 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) - (1 : Rat)) = N3.frac (1279359232591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24785085497882002056869 : Int) * (1279359232591 : Int) * (11231962347844891890307102146560000 : Int) = (31709027962272641307346607380217579 : Int) * 5107705122938974405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) - (1 : Rat))) = N3.frac (31709027962272641307346607380217579) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (826336340473 : Int) * (4387485292126910894651211776 : Int) = (2169779208901431887582265625 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.lo) = N3.frac (2169779208901431887582265625) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11231962347844891890307102146560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31709027962272641307346607380217579 : Int) * 4387485292126910894651211776 + (2169779208901431887582265625 : Int) * 11231962347844891890307102146560000) * (11231962347844891890307102146560000 : Int) = (37263662737060306939557207380217579 : Int) * 11231962347844891890307102146560000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.lo)) = N3.frac (37263662737060306939557207380217579) (11231962347844891890307102146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((434797811029 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (159919904085 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) - (1 : Rat)) = N3.frac (159919904085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (280799058696122297257677553664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24785085497882002056869 : Int) * (159919904085 : Int) * (280799058696122297257677553664000 : Int) = (792725699111962847916452639081973 : Int) * 5107705122938974405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) - (1 : Rat))) = N3.frac (792725699111962847916452639081973) (280799058696122297257677553664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (413168170237 : Int) * (2193742646063455447325605888 : Int) = (1084889604452028834863828125 : Int) * 1021541024587794881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.hi) = N3.frac (1084889604452028834863828125) (2193742646063455447325605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (280799058696122297257677553664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (280799058696122297257677553664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((792725699111962847916452639081973 : Int) * 2193742646063455447325605888 + (1084889604452028834863828125 : Int) * 280799058696122297257677553664000) * (280799058696122297257677553664000 : Int) = (931591568481822538779022639081973 : Int) * 280799058696122297257677553664000 * 2193742646063455447325605888 := rfl
  have hBridge77 : ((q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.hi)) = N3.frac (931591568481822538779022639081973) (280799058696122297257677553664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11231962347844891890307102146560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3647789157767 : Int) * 11231962347844891890307102146560000 ≤ (37263662737060306939557207380217579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5279488094221241117290631008354304 rfl
  have hInt80 : (37263662737060306939557207380217579 : Int) * 1099511627776 < ((3647789157767 : Int)+1) * 11231962347844891890307102146560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5952474253623650773016471138205695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.lo))) = N3.frac (3647789157767) 1099511627776 := root129_rdn_cert (3647789157767 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (280799058696122297257677553664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3647789157985 : Int)-1) * 280799058696122297257677553664000 < (931591568481822538779022639081973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17929040616709699995953474306047 rfl
  have hInt84 : (931591568481822538779022639081973 : Int) * 1099511627776 ≤ (3647789157985 : Int) * 280799058696122297257677553664000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262870018079412597261724079357952 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.hi))) = N3.frac (3647789157985) 1099511627776 := root129_rup_cert (3647789157985 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082F02.g.lo = N3.frac (3647789157767) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3647789157767 : Int) * 1099511627776 = (3647789157767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.lo))) = q11EdgeS003G023082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082F02.g.hi = N3.frac (3647789157985) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3647789157985 : Int) * 1099511627776 = (3647789157985 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082F02AtanValue.hi))) = q11EdgeS003G023082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082F02.l.lo = N3.frac (3478382488143) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3478382488143 : Int) * 2199023255552 = (3478382488143 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.lo) = q11EdgeS003G023082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082F02.l.hi = N3.frac (434797811029) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (434797811029 : Int) * 274877906944 = (434797811029 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082F02LogValue.hi) = q11EdgeS003G023082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082F02.a.lo = N3.frac (826336340473) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (826336340473 : Int) * 549755813888 = (826336340473 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082F02AtanValue.lo = q11EdgeS003G023082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082F02.a.hi = N3.frac (413168170237) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (413168170237 : Int) * 274877906944 = (413168170237 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G023082F02AtanValue.hi = q11EdgeS003G023082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082F02_exact : edge (q11EdgeS003G023082X + frequencyEdge 2) q11EdgeS003G023082Y = q11EdgeS003G023082F02 := by
  rw [q11EdgeS003G023082F02U_exact]
  exact q11EdgeS003G023082F02AtU_exact

end Li2Lean.P0.Q11Data
end
