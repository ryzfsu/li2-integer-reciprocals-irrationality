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
def q11EdgeS000G038082P00U : Rat := ((673765885886896261959 : Rat) / 312772648958280205000)
def q11EdgeS000G038082P00LogArgument : Rat := ((454407280985615747670736166906847150517681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082P00AtanArgument : Rat := ((673765885886896261959 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082P00U_exact : q11EdgeS000G038082X - pinnedEdge 0 = q11EdgeS000G038082P00U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (8 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (673765885886896261959 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 0) = N3.frac (673765885886896261959) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P00U = N3.frac (673765885886896261959) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673765885886896261959 : Int) * 312772648958280205000 = (673765885886896261959 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 0) = q11EdgeS000G038082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P00LogArgument_exact : q11EdgeS000G038082P00U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P00LogArgument := by
  have hBridge1 : q11EdgeS000G038082P00U = N3.frac (673765885886896261959) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673765885886896261959 : Int) * (673765885886896261959 : Int) * (97826729936379579405966631294842025000000 : Int) = (453960468984954115470579916906847150517681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082P00U * q11EdgeS000G038082P00U) = N3.frac (453960468984954115470579916906847150517681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00U ^ 2) = (q11EdgeS000G038082P00U * q11EdgeS000G038082P00U) := pow_two q11EdgeS000G038082P00U
  have hBridge8 : (q11EdgeS000G038082P00U ^ 2) = N3.frac (453960468984954115470579916906847150517681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453960468984954115470579916906847150517681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (454407280985615747670736166906847150517681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P00U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (454407280985615747670736166906847150517681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P00LogArgument = N3.frac (454407280985615747670736166906847150517681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454407280985615747670736166906847150517681 : Int) * 97826729936379579405966631294842025000000 = (454407280985615747670736166906847150517681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P00U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P00AtanArgument_exact : q11EdgeS000G038082P00U / q11EdgeS000G038082Y = q11EdgeS000G038082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P00U = N3.frac (673765885886896261959) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673765885886896261959 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (673765885886896261959 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P00U / q11EdgeS000G038082Y) = N3.frac (673765885886896261959) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P00AtanArgument = N3.frac (673765885886896261959) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673765885886896261959 : Int) * 21137928012500000000 = (673765885886896261959 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P00U / q11EdgeS000G038082Y) = q11EdgeS000G038082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P00LogK : Int := 2
def q11EdgeS000G038082P00LogDown : Rat := ((319203458959 : Rat) / 274877906944)
def q11EdgeS000G038082P00LogUp : Rat := ((1276813835837 : Rat) / 1099511627776)
def q11EdgeS000G038082P00LogY : Rat := ((44325552015 : Rat) / 594081365903)
theorem q11EdgeS000G038082P00LogK_exact : logRed q11EdgeS000G038082P00LogArgument = q11EdgeS000G038082P00LogK := by
  have hBridge1 : q11EdgeS000G038082P00LogArgument = N3.frac (454407280985615747670736166906847150517681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (38670399567683201152441194956735322192721 : Int) * 454407280985615747670736166906847150517681 + (-179624844187330622789267758399900974233088 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P00LogArgument.num = (454407280985615747670736166906847150517681 : Int) ∧ q11EdgeS000G038082P00LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (38670399567683201152441194956735322192721) (-179624844187330622789267758399900974233088) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454407280985615747670736166906847150517681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454407280985615747670736166906847150517681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454407280985615747670736166906847150517681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454407280985615747670736166906847150517681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (454407280985615747670736166906847150517681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P00LogArgument / pow2z (2 : Int)) = N3.frac (454407280985615747670736166906847150517681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391306919745518317623866525179368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391306919745518317623866525179368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454407280985615747670736166906847150517681 : Int) * 3 ≤ (4 : Int) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202005836025226027483257599996930948446957 rfl
  have hBridge42 : (q11EdgeS000G038082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391306919745518317623866525179368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391306919745518317623866525179368099999999 rfl
  have hInt45 : (2 : Int) * 391306919745518317623866525179368100000000 ≤ (454407280985615747670736166906847150517681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580608003465810607764475450361805251553043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454407280985615747670736166906847150517681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G038082P00LogDown_exact : rdn (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK) = q11EdgeS000G038082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogArgument = N3.frac (454407280985615747670736166906847150517681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454407280985615747670736166906847150517681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (454407280985615747670736166906847150517681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK) = N3.frac (454407280985615747670736166906847150517681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391306919745518317623866525179368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276813835836 : Int) * 391306919745518317623866525179368100000000 ≤ (454407280985615747670736166906847150517681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315532267779984280036871738107485778707456 rfl
  have hInt18 : (454407280985615747670736166906847150517681 : Int) * 1099511627776 < ((1276813835836 : Int)+1) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75774651965534037586994787071882321292543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK)) = N3.frac (1276813835836) 1099511627776 := root129_rdn_cert (1276813835836 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P00LogDown = N3.frac (319203458959) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276813835836 : Int) * 274877906944 = (319203458959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK)) = q11EdgeS000G038082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P00LogUp_exact : rup (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK) = q11EdgeS000G038082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogArgument = N3.frac (454407280985615747670736166906847150517681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454407280985615747670736166906847150517681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (454407280985615747670736166906847150517681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK) = N3.frac (454407280985615747670736166906847150517681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391306919745518317623866525179368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276813835837 : Int)-1) * 391306919745518317623866525179368100000000 < (454407280985615747670736166906847150517681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315532267779984280036871738107485778707455 rfl
  have hInt18 : (454407280985615747670736166906847150517681 : Int) * 1099511627776 ≤ (1276813835837 : Int) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75774651965534037586994787071882321292544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK)) = N3.frac (1276813835837) 1099511627776 := root129_rup_cert (1276813835837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P00LogUp = N3.frac (1276813835837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276813835837 : Int) * 1099511627776 = (1276813835837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P00LogArgument / pow2z q11EdgeS000G038082P00LogK)) = q11EdgeS000G038082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P00LogY_exact : logCoordinate q11EdgeS000G038082P00LogDown = q11EdgeS000G038082P00LogY := by
  have hBridge1 : q11EdgeS000G038082P00LogDown = N3.frac (319203458959) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319203458959 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44325552015 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P00LogDown - (1 : Rat)) = N3.frac (44325552015) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319203458959 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594081365903 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P00LogDown + (1 : Rat)) = N3.frac (594081365903) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44325552015 : Int) * 274877906944 * (594081365903 : Int) = (44325552015 : Int) * 274877906944 * (594081365903 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P00LogDown - (1 : Rat)) / (q11EdgeS000G038082P00LogDown + (1 : Rat))) = N3.frac (44325552015) (594081365903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P00LogDown = ((q11EdgeS000G038082P00LogDown - (1 : Rat)) / (q11EdgeS000G038082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P00LogDown = N3.frac (44325552015) (594081365903) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt23 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44325552015 : Int) * 594081365903 = (44325552015 : Int) * 594081365903 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P00LogDown = q11EdgeS000G038082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P00LogH0 : Rat := ((422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548 : Rat) / 421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773)
def q11EdgeS000G038082P00LogH1 : Rat := ((1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077 : Rat) / 3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991)
def q11EdgeS000G038082P00LogH2 : Rat := ((3398578352153019669006085382052590150657845883841206009937344893654925408 : Rat) / 16925297532190729529686531930596789490964637320443372920587192781168677665)
def q11EdgeS000G038082P00LogH3 : Rat := ((1376135826859068993969189151415197929131734716791 : Rat) / 9591233118276221193911428144858871257006858810637)
def q11EdgeS000G038082P00LogH4 : Rat := ((3899942153497826116101524 : Rat) / 34940334262004242929535491)
def q11EdgeS000G038082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P00LogP1 : Rat := ((1964754561434470560225 : Rat) / 352932669313174171005409)
def q11EdgeS000G038082P00LogP2 : Rat := ((3860260486677558750833352540152225352050625 : Rat) / 124561469068522353167680884998167159181907257281)
def q11EdgeS000G038082P00LogP3 : Rat := ((7584464399524982828306522053594938258476160327136507896311390625 : Rat) / 43961811771923972804380602417134518158349707325826942650875825405632929)
def q11EdgeS000G038082P00LogP4 : Rat := ((14901611025004062742030106624145581014501143212893129191028237662481936720892562890625 : Rat) / 15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961)
def q11EdgeS000G038082P00LogP5 : Rat := ((29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625 : Rat) / 5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049)
def q11EdgeS000G038082P00LogP6 : Rat := ((57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625 : Rat) / 1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041)
theorem q11EdgeS000G038082P00LogH6_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 6 0 = q11EdgeS000G038082P00LogH6 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P00LogH5_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 5 1 = q11EdgeS000G038082P00LogH5 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964754561434470560225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352932669313174171005409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH6)) = q11EdgeS000G038082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 5 0 q11EdgeS000G038082P00LogH6 q11EdgeS000G038082P00LogH5 q11EdgeS000G038082P00LogH6_exact hBridge32
theorem q11EdgeS000G038082P00LogH4_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 4 2 = q11EdgeS000G038082P00LogH4 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH4 = N3.frac (3899942153497826116101524) (34940334262004242929535491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3882259362444915881059499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964754561434470560225 : Int) * (1 : Int) * (3882259362444915881059499 : Int) = (1964754561434470560225 : Int) * 352932669313174171005409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH5) = N3.frac (1964754561434470560225) (3882259362444915881059499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3882259362444915881059499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34940334262004242929535491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3882259362444915881059499 + (1964754561434470560225 : Int) * 9) * (34940334262004242929535491 : Int) = (3899942153497826116101524 : Int) * 9 * 3882259362444915881059499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH5)) = N3.frac (3899942153497826116101524) (34940334262004242929535491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34940334262004242929535491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34940334262004242929535491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3899942153497826116101524 : Int) * 34940334262004242929535491 = (3899942153497826116101524 : Int) * 34940334262004242929535491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH5)) = q11EdgeS000G038082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 4 1 q11EdgeS000G038082P00LogH5 q11EdgeS000G038082P00LogH4 q11EdgeS000G038082P00LogH5_exact hBridge32
theorem q11EdgeS000G038082P00LogH3_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 3 3 = q11EdgeS000G038082P00LogH3 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH3 = N3.frac (1376135826859068993969189151415197929131734716791) (9591233118276221193911428144858871257006858810637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P00LogH4 = N3.frac (3899942153497826116101524) (34940334262004242929535491) := rfl
  have hInt19 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34940334262004242929535491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1370176159753745884844489734979838751000979830091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964754561434470560225 : Int) * (3899942153497826116101524 : Int) * (1370176159753745884844489734979838751000979830091 : Int) = (851381015046158446385630919337025447250698100 : Int) * 352932669313174171005409 * 34940334262004242929535491 := rfl
  have hBridge23 : ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH4) = N3.frac (851381015046158446385630919337025447250698100) (1370176159753745884844489734979838751000979830091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1370176159753745884844489734979838751000979830091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9591233118276221193911428144858871257006858810637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1370176159753745884844489734979838751000979830091 + (851381015046158446385630919337025447250698100 : Int) * 7) * (9591233118276221193911428144858871257006858810637 : Int) = (1376135826859068993969189151415197929131734716791 : Int) * 7 * 1370176159753745884844489734979838751000979830091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH4)) = N3.frac (1376135826859068993969189151415197929131734716791) (9591233118276221193911428144858871257006858810637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9591233118276221193911428144858871257006858810637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9591233118276221193911428144858871257006858810637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1376135826859068993969189151415197929131734716791 : Int) * 9591233118276221193911428144858871257006858810637 = (1376135826859068993969189151415197929131734716791 : Int) * 9591233118276221193911428144858871257006858810637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH4)) = q11EdgeS000G038082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 3 2 q11EdgeS000G038082P00LogH4 q11EdgeS000G038082P00LogH3 q11EdgeS000G038082P00LogH4_exact hBridge32
theorem q11EdgeS000G038082P00LogH2_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 2 4 = q11EdgeS000G038082P00LogH2 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH2 = N3.frac (3398578352153019669006085382052590150657845883841206009937344893654925408) (16925297532190729529686531930596789490964637320443372920587192781168677665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P00LogH3 = N3.frac (1376135826859068993969189151415197929131734716791) (9591233118276221193911428144858871257006858810637) := rfl
  have hInt19 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9591233118276221193911428144858871257006858810637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3385059506438145905937306386119357898192927464088674584117438556233735533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964754561434470560225 : Int) * (1376135826859068993969189151415197929131734716791 : Int) * (3385059506438145905937306386119357898192927464088674584117438556233735533 : Int) = (2703769142974752613755799186646450492983683950506285163981267484237975 : Int) * 352932669313174171005409 * 9591233118276221193911428144858871257006858810637 := rfl
  have hBridge23 : ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH3) = N3.frac (2703769142974752613755799186646450492983683950506285163981267484237975) (3385059506438145905937306386119357898192927464088674584117438556233735533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3385059506438145905937306386119357898192927464088674584117438556233735533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16925297532190729529686531930596789490964637320443372920587192781168677665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3385059506438145905937306386119357898192927464088674584117438556233735533 + (2703769142974752613755799186646450492983683950506285163981267484237975 : Int) * 5) * (16925297532190729529686531930596789490964637320443372920587192781168677665 : Int) = (3398578352153019669006085382052590150657845883841206009937344893654925408 : Int) * 5 * 3385059506438145905937306386119357898192927464088674584117438556233735533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH3)) = N3.frac (3398578352153019669006085382052590150657845883841206009937344893654925408) (16925297532190729529686531930596789490964637320443372920587192781168677665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16925297532190729529686531930596789490964637320443372920587192781168677665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16925297532190729529686531930596789490964637320443372920587192781168677665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3398578352153019669006085382052590150657845883841206009937344893654925408 : Int) * 16925297532190729529686531930596789490964637320443372920587192781168677665 = (3398578352153019669006085382052590150657845883841206009937344893654925408 : Int) * 16925297532190729529686531930596789490964637320443372920587192781168677665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH3)) = q11EdgeS000G038082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 2 3 q11EdgeS000G038082P00LogH3 q11EdgeS000G038082P00LogH2 q11EdgeS000G038082P00LogH3_exact hBridge32
theorem q11EdgeS000G038082P00LogH1_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 1 5 = q11EdgeS000G038082P00LogH1 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH1 = N3.frac (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077) (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P00LogH2 = N3.frac (3398578352153019669006085382052590150657845883841206009937344893654925408) (16925297532190729529686531930596789490964637320443372920587192781168677665) := rfl
  have hInt19 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16925297532190729529686531930596789490964637320443372920587192781168677665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194698087391150722726621783263133372226610873885609637145461077118083096819255809931186418497997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964754561434470560225 : Int) * (3398578352153019669006085382052590150657845883841206009937344893654925408 : Int) * (1194698087391150722726621783263133372226610873885609637145461077118083096819255809931186418497997 : Int) = (1335474463957018361046179276332354405048650370776143432241841750823137961715616875568869339360 : Int) * 352932669313174171005409 * 16925297532190729529686531930596789490964637320443372920587192781168677665 := rfl
  have hBridge23 : ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH2) = N3.frac (1335474463957018361046179276332354405048650370776143432241841750823137961715616875568869339360) (1194698087391150722726621783263133372226610873885609637145461077118083096819255809931186418497997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194698087391150722726621783263133372226610873885609637145461077118083096819255809931186418497997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1194698087391150722726621783263133372226610873885609637145461077118083096819255809931186418497997 + (1335474463957018361046179276332354405048650370776143432241841750823137961715616875568869339360 : Int) * 3) * (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 : Int) = (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077 : Int) * 3 * 1194698087391150722726621783263133372226610873885609637145461077118083096819255809931186418497997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH2)) = N3.frac (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077) (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077 : Int) * 3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 = (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077 : Int) * 3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH2)) = q11EdgeS000G038082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 1 4 q11EdgeS000G038082P00LogH2 q11EdgeS000G038082P00LogH1 q11EdgeS000G038082P00LogH2_exact hBridge32
theorem q11EdgeS000G038082P00LogH0_exact : hsum (q11EdgeS000G038082P00LogY ^ 2) 0 6 = q11EdgeS000G038082P00LogH0 := by
  have hBridge1 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt2 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge6 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge8 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P00LogH0 = N3.frac (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548) (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P00LogH1 = N3.frac (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077) (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991) := rfl
  have hInt19 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964754561434470560225 : Int) * (1198704510783021777809760321092130435441756824997938067442186602370552510704402660557893026516077 : Int) * (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) = (785053385124339179886063068801989938139660521964243638905877722484032367809133237493392420568041506617752584719745775 : Int) * 352932669313174171005409 * 3584094262173452168179865349789400116679832621656828911436383231354249290457767429793559255493991 := rfl
  have hBridge23 : ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH1) = N3.frac (785053385124339179886063068801989938139660521964243638905877722484032367809133237493392420568041506617752584719745775) (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 + (785053385124339179886063068801989938139660521964243638905877722484032367809133237493392420568041506617752584719745775 : Int) * 1) * (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) = (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548 : Int) * 1 * 421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH1)) = N3.frac (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548) (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548 : Int) * 421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 = (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548 : Int) * 421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P00LogY ^ 2) * q11EdgeS000G038082P00LogH1)) = q11EdgeS000G038082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 0 5 q11EdgeS000G038082P00LogH1 q11EdgeS000G038082P00LogH0 q11EdgeS000G038082P00LogH1_exact hBridge32
theorem q11EdgeS000G038082P00LogP0_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P00LogP0 := by
  have hBridge1 : q11EdgeS000G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P00LogP1_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P00LogP1 := by
  have hBridge1 : q11EdgeS000G038082P00LogP1 = N3.frac (1964754561434470560225) (352932669313174171005409) := rfl
  have hBridge2 : q11EdgeS000G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt4 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge8 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge10 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1964754561434470560225 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 1 * 352932669313174171005409 := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogP0 * (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1964754561434470560225 : Int) * 352932669313174171005409 = (1964754561434470560225 : Int) * 352932669313174171005409 := rfl
  have hBridge19 : (q11EdgeS000G038082P00LogP0 * (q11EdgeS000G038082P00LogY ^ 2)) = q11EdgeS000G038082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 0 q11EdgeS000G038082P00LogP0 q11EdgeS000G038082P00LogP1 q11EdgeS000G038082P00LogP0_exact hBridge19
theorem q11EdgeS000G038082P00LogP2_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P00LogP2 := by
  have hBridge1 : q11EdgeS000G038082P00LogP2 = N3.frac (3860260486677558750833352540152225352050625) (124561469068522353167680884998167159181907257281) := rfl
  have hBridge2 : q11EdgeS000G038082P00LogP1 = N3.frac (1964754561434470560225) (352932669313174171005409) := rfl
  have hBridge3 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt4 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge8 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge10 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge9.trans hBridge8
  have hInt11 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124561469068522353167680884998167159181907257281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1964754561434470560225 : Int) * (1964754561434470560225 : Int) * (124561469068522353167680884998167159181907257281 : Int) = (3860260486677558750833352540152225352050625 : Int) * 352932669313174171005409 * 352932669313174171005409 := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogP1 * (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (3860260486677558750833352540152225352050625) (124561469068522353167680884998167159181907257281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124561469068522353167680884998167159181907257281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124561469068522353167680884998167159181907257281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3860260486677558750833352540152225352050625 : Int) * 124561469068522353167680884998167159181907257281 = (3860260486677558750833352540152225352050625 : Int) * 124561469068522353167680884998167159181907257281 := rfl
  have hBridge19 : (q11EdgeS000G038082P00LogP1 * (q11EdgeS000G038082P00LogY ^ 2)) = q11EdgeS000G038082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 1 q11EdgeS000G038082P00LogP1 q11EdgeS000G038082P00LogP2 q11EdgeS000G038082P00LogP1_exact hBridge19
theorem q11EdgeS000G038082P00LogP3_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P00LogP3 := by
  have hBridge1 : q11EdgeS000G038082P00LogP3 = N3.frac (7584464399524982828306522053594938258476160327136507896311390625) (43961811771923972804380602417134518158349707325826942650875825405632929) := rfl
  have hBridge2 : q11EdgeS000G038082P00LogP2 = N3.frac (3860260486677558750833352540152225352050625) (124561469068522353167680884998167159181907257281) := rfl
  have hBridge3 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt4 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge8 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge10 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge9.trans hBridge8
  have hInt11 : (124561469068522353167680884998167159181907257281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43961811771923972804380602417134518158349707325826942650875825405632929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3860260486677558750833352540152225352050625 : Int) * (1964754561434470560225 : Int) * (43961811771923972804380602417134518158349707325826942650875825405632929 : Int) = (7584464399524982828306522053594938258476160327136507896311390625 : Int) * 124561469068522353167680884998167159181907257281 * 352932669313174171005409 := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogP2 * (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (7584464399524982828306522053594938258476160327136507896311390625) (43961811771923972804380602417134518158349707325826942650875825405632929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43961811771923972804380602417134518158349707325826942650875825405632929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43961811771923972804380602417134518158349707325826942650875825405632929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7584464399524982828306522053594938258476160327136507896311390625 : Int) * 43961811771923972804380602417134518158349707325826942650875825405632929 = (7584464399524982828306522053594938258476160327136507896311390625 : Int) * 43961811771923972804380602417134518158349707325826942650875825405632929 := rfl
  have hBridge19 : (q11EdgeS000G038082P00LogP2 * (q11EdgeS000G038082P00LogY ^ 2)) = q11EdgeS000G038082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 2 q11EdgeS000G038082P00LogP2 q11EdgeS000G038082P00LogP3 q11EdgeS000G038082P00LogP2_exact hBridge19
theorem q11EdgeS000G038082P00LogP4_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P00LogP4 := by
  have hBridge1 : q11EdgeS000G038082P00LogP4 = N3.frac (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625) (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961) := rfl
  have hBridge2 : q11EdgeS000G038082P00LogP3 = N3.frac (7584464399524982828306522053594938258476160327136507896311390625) (43961811771923972804380602417134518158349707325826942650875825405632929) := rfl
  have hBridge3 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt4 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge8 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge10 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge9.trans hBridge8
  have hInt11 : (43961811771923972804380602417134518158349707325826942650875825405632929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7584464399524982828306522053594938258476160327136507896311390625 : Int) * (1964754561434470560225 : Int) * (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 : Int) = (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625 : Int) * 43961811771923972804380602417134518158349707325826942650875825405632929 * 352932669313174171005409 := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogP3 * (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625) (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625 : Int) * 15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 = (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625 : Int) * 15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 := rfl
  have hBridge19 : (q11EdgeS000G038082P00LogP3 * (q11EdgeS000G038082P00LogY ^ 2)) = q11EdgeS000G038082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 3 q11EdgeS000G038082P00LogP3 q11EdgeS000G038082P00LogP4 q11EdgeS000G038082P00LogP3_exact hBridge19
theorem q11EdgeS000G038082P00LogP5_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P00LogP5 := by
  have hBridge1 : q11EdgeS000G038082P00LogP5 = N3.frac (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625) (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049) := rfl
  have hBridge2 : q11EdgeS000G038082P00LogP4 = N3.frac (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625) (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961) := rfl
  have hBridge3 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt4 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge8 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge10 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge9.trans hBridge8
  have hInt11 : (15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14901611025004062742030106624145581014501143212893129191028237662481936720892562890625 : Int) * (1964754561434470560225 : Int) * (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 : Int) = (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625 : Int) * 15515559576508450944501581600819913925020920440072852430460533469066014244405919609495927512961 * 352932669313174171005409 := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogP4 * (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625) (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625 : Int) * 5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 = (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625 : Int) * 5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 := rfl
  have hBridge19 : (q11EdgeS000G038082P00LogP4 * (q11EdgeS000G038082P00LogY ^ 2)) = q11EdgeS000G038082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 4 q11EdgeS000G038082P00LogP4 q11EdgeS000G038082P00LogP5 q11EdgeS000G038082P00LogP4_exact hBridge19
theorem q11EdgeS000G038082P00LogP6_exact : (q11EdgeS000G038082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P00LogP6 := by
  have hBridge1 : q11EdgeS000G038082P00LogP6 = N3.frac (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625) (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041) := rfl
  have hBridge2 : q11EdgeS000G038082P00LogP5 = N3.frac (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625) (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049) := rfl
  have hBridge3 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hInt4 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge8 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge10 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge9.trans hBridge8
  have hInt11 : (5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29278008234098928606222370011537213105045142362574405124243604509832703213500018441404004151750889150390625 : Int) * (1964754561434470560225 : Int) * (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 : Int) = (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625 : Int) * 5475947857224709800956582929886448847092337850390184193622781874576464120659063707979028774024380268824416402248606049 * 352932669313174171005409 := rfl
  have hBridge15 : (q11EdgeS000G038082P00LogP5 * (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625) (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625 : Int) * 1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 = (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625 : Int) * 1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 := rfl
  have hBridge19 : (q11EdgeS000G038082P00LogP5 * (q11EdgeS000G038082P00LogY ^ 2)) = q11EdgeS000G038082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00LogY ^ 2) 5 q11EdgeS000G038082P00LogP5 q11EdgeS000G038082P00LogP6 q11EdgeS000G038082P00LogP5_exact hBridge19
def q11EdgeS000G038082P00LogPositive : QI := ⟨((422156400595 : Rat) / 274877906944), ((844312801191 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P00LogPositive_exact : logPos q11EdgeS000G038082P00LogArgument q11EdgeS000G038082P00LogK = q11EdgeS000G038082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P00LogArgument q11EdgeS000G038082P00LogK q11EdgeS000G038082P00LogDown q11EdgeS000G038082P00LogUp q11EdgeS000G038082P00LogY q11EdgeS000G038082P00LogH0 q11EdgeS000G038082P00LogP6 q11EdgeS000G038082P00LogPositive
    q11EdgeS000G038082P00LogDown_exact q11EdgeS000G038082P00LogUp_exact q11EdgeS000G038082P00LogY_exact q11EdgeS000G038082P00LogH0_exact q11EdgeS000G038082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00LogDown = N3.frac (319203458959) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G038082P00LogUp = N3.frac (1276813835837) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P00LogY = N3.frac (44325552015) (594081365903) := rfl
  have hBridge7 : q11EdgeS000G038082P00LogH0 = N3.frac (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548) (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773) := rfl
  have hBridge8 : q11EdgeS000G038082P00LogP6 = N3.frac (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625) (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319203458959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319203458958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594081365903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594081365902 rfl
  have hInt15 : (0 : Int) * 594081365903 ≤ (44325552015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44325552015 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G038082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44325552015 : Int) * (422433038391426993853542948670058551164249675002008426547860082064871769658557038751878608020445322206097815557862411548 : Int) * (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) = (18724577616073689146130303263311155382726487777748369740415478954508642230305468811040765918776045312909823273687906565284210669220 : Int) * 594081365903 * 421647985006302654673656885601256561226110014480044182908954204342387737290747905514385215599877280699480062973142665773 := rfl
  have hBridge21 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0) = N3.frac (18724577616073689146130303263311155382726487777748369740415478954508642230305468811040765918776045312909823273687906565284210669220) (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18724577616073689146130303263311155382726487777748369740415478954508642230305468811040765918776045312909823273687906565284210669220 : Int) * (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) = (37449155232147378292260606526622310765452975555496739480830957909017284460610937622081531837552090625819646547375813130568421338440 : Int) * 1 * 250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) = N3.frac (37449155232147378292260606526622310765452975555496739480830957909017284460610937622081531837552090625819646547375813130568421338440) (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1148145942267960488944874077403053932569957840100925237191784919307499399273782340356497802463225126405714300365764962779171956669850789856550074245459023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44325552015 : Int) * (57524100227661858344029898920015073589206228258946552945901975503350202566443869092528139196100124613404830124202714121337890625 : Int) * (1148145942267960488944874077403053932569957840100925237191784919307499399273782340356497802463225126405714300365764962779171956669850789856550074245459023 : Int) = (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * 594081365903 * 1932640894270073193457259821154545579909585585877734867418691603006973433274557147756305566055385696633828964329519758610195784620923089119041 := rfl
  have hBridge31 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) = N3.frac (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375) (1148145942267960488944874077403053932569957840100925237191784919307499399273782340356497802463225126405714300365764962779171956669850789856550074245459023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594081365903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44325552015 : Int) * (44325552015 : Int) * (352932669313174171005409 : Int) = (1964754561434470560225 : Int) * 594081365903 * 594081365903 := rfl
  have hBridge36 : (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) = N3.frac (1964754561434470560225) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G038082P00LogY ^ 2) = (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogY) := pow_two q11EdgeS000G038082P00LogY
  have hBridge38 : (q11EdgeS000G038082P00LogY ^ 2) = N3.frac (1964754561434470560225) (352932669313174171005409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352932669313174171005409 - (1964754561434470560225 : Int) * 1) * (352932669313174171005409 : Int) = (350967914751739700445184 : Int) * 1 * 352932669313174171005409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2)) = N3.frac (350967914751739700445184) (352932669313174171005409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1148145942267960488944874077403053932569957840100925237191784919307499399273782340356497802463225126405714300365764962779171956669850789856550074245459023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352932669313174171005409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1141754284103661305242429400651274275104615333892743688158572018978820484372235313700731759864860288719192356455563425875929601380120966402666782364008448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350967914751739700445184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * 352932669313174171005409 * (1141754284103661305242429400651274275104615333892743688158572018978820484372235313700731759864860288719192356455563425875929601380120966402666782364008448 : Int) = (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * 1148145942267960488944874077403053932569957840100925237191784919307499399273782340356497802463225126405714300365764962779171956669850789856550074245459023 * (350967914751739700445184 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))) = N3.frac (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375) (1141754284103661305242429400651274275104615333892743688158572018978820484372235313700731759864860288719192356455563425875929601380120966402666782364008448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1141754284103661305242429400651274275104615333892743688158572018978820484372235313700731759864860288719192356455563425875929601380120966402666782364008448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) = (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * 1 * 1141754284103661305242429400651274275104615333892743688158572018978820484372235313700731759864860288719192356455563425875929601380120966402666782364008448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2)))) = N3.frac (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375) (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G038082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G038082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G038082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G038082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276813835837 : Int) * 274877906944 - (319203458959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G038082P00LogUp - q11EdgeS000G038082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276813835836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319203458959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1276813835836 : Int) = (1 : Int) * 1099511627776 * (319203458959 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G038082P00LogUp - q11EdgeS000G038082P00LogDown) / q11EdgeS000G038082P00LogDown) = N3.frac (1) (1276813835836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37449155232147378292260606526622310765452975555496739480830957909017284460610937622081531837552090625819646547375813130568421338440 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 - (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * 250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019) * (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) = (85347090396367371225121766422399107705974198276166744686538395724703477414378837746791681585041168349829107557829966589738879686424386392901582305874865 : Int) * 250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) = N3.frac (85347090396367371225121766422399107705974198276166744686538395724703477414378837746791681585041168349829107557829966589738879686424386392901582305874865) (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G038082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((85347090396367371225121766422399107705974198276166744686538395724703477414378837746791681585041168349829107557829966589738879686424386392901582305874865 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) * (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 : Int) = (418067385346917623767681539487582325861805990809186300171750600368406650548554348099888983061741143792329424755526861767115751588223117452185684083171542688436102456933 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogK : Rat) * L2.lo)) = N3.frac (418067385346917623767681539487582325861805990809186300171750600368406650548554348099888983061741143792329424755526861767115751588223117452185684083171542688436102456933) (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37449155232147378292260606526622310765452975555496739480830957909017284460610937622081531837552090625819646547375813130568421338440 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 + (2549787496757299043859859049294320468962413413253898321708529496265005210619694213038706881787896358699457563922586315189537692288818359375 : Int) * 250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019) * (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) = (85347090396372470800115281020486827424072786917104669513364903521346894473371367757212920973467245763592683350547365504866724859054765468286159942593615 : Int) * 250493210862791945152341009309955511306348185829651756518341081605000280850125044352422354698884238437124455073001050086910447338019 * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) = N3.frac (85347090396372470800115281020486827424072786917104669513364903521346894473371367757212920973467245763592683350547365504866724859054765468286159942593615) (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276813835836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((85347090396372470800115281020486827424072786917104669513364903521346894473371367757212920973467245763592683350547365504866724859054765468286159942593615 : Int) * 1276813835836 + (1 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) * (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) = (85347090396819581511190906307834995890701728402102372867267151800335041910115988389450677708222239430838821420896379816272589088746999579038376820485199 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 * 1276813835836 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogUp - q11EdgeS000G038082P00LogDown) / q11EdgeS000G038082P00LogDown)) = N3.frac (85347090396819581511190906307834995890701728402102372867267151800335041910115988389450677708222239430838821420896379816272589088746999579038376820485199) (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G038082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85347090396819581511190906307834995890701728402102372867267151800335041910115988389450677708222239430838821420896379816272589088746999579038376820485199 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224) * (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 : Int) = (418067385347133254435945401224614047687391336805369172207651370274223829362438950962074373823857245245495645240704509126607529846917850410031717234793578175803096734107 : Int) * 570877142051830652621214700325637137552307666946371844079286009489410242186117656850365879932430144359596178227781712937964800690060483201333391182004224 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogUp - q11EdgeS000G038082P00LogDown) / q11EdgeS000G038082P00LogDown)) + ((q11EdgeS000G038082P00LogK : Rat) * L2.hi)) = N3.frac (418067385347133254435945401224614047687391336805369172207651370274223829362438950962074373823857245245495645240704509126607529846917850410031717234793578175803096734107) (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688625602380 : Int) * 272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 ≤ (418067385346917623767681539487582325861805990809186300171750600368406650548554348099888983061741143792329424755526861767115751588223117452185684083171542688436102456933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91623914929979659306503722375065471664448213120243685074423668438394236079108370297237928599176941906239756722144932826789657192448394423171595443450224187515766571008 rfl
  have hInt114 : (418067385346917623767681539487582325861805990809186300171750600368406650548554348099888983061741143792329424755526861767115751588223117452185684083171542688436102456933 : Int) * 1099511627776 < ((1688625602380 : Int)+1) * 272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180591519169136977265959647149717251548894294693387298316043979824302145578548135692964917895702849524994688004694949517439469113160585374827496268549775812484233428991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogK : Rat) * L2.lo))) = N3.frac (1688625602380) 1099511627776 := root129_rdn_cert (1688625602380 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688625602382 : Int)-1) * 272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 < (418067385347133254435945401224614047687391336805369172207651370274223829362438950962074373823857245245495645240704509126607529846917850410031717234793578175803096734107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56496907892088305093591675847652888726299620070579331240636509294018497246219457847942985174247265230396840760218407788853190445766515949576157156771586179577027756031 rfl
  have hInt118 : (418067385347133254435945401224614047687391336805369172207651370274223829362438950962074373823857245245495645240704509126607529846917850410031717234793578175803096734107 : Int) * 1099511627776 ≤ (1688625602382 : Int) * 272215434099116636572463369524782723213342507813630983390467648262696381657656505990202846494879791431234444726839882344229126305608979797999091712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215718526207028331478871693677129834487042887743051652149831138968677884411437048142259861320632526200837603966621474555375935859842463848422934555228413820422972243968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogUp - q11EdgeS000G038082P00LogDown) / q11EdgeS000G038082P00LogDown)) + ((q11EdgeS000G038082P00LogK : Rat) * L2.hi))) = N3.frac (1688625602382) 1099511627776 := root129_rup_cert (1688625602382 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G038082P00LogPositive.lo = N3.frac (422156400595) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G038082P00LogPositive.hi = N3.frac (844312801191) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688625602380 : Int) * 274877906944 = (422156400595 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogK : Rat) * L2.lo))) = q11EdgeS000G038082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688625602382 : Int) * 549755813888 = (844312801191 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P00LogY * q11EdgeS000G038082P00LogP6) / ((1 : Rat) - (q11EdgeS000G038082P00LogY ^ 2))))) + ((q11EdgeS000G038082P00LogUp - q11EdgeS000G038082P00LogDown) / q11EdgeS000G038082P00LogDown)) + ((q11EdgeS000G038082P00LogK : Rat) * L2.hi))) = q11EdgeS000G038082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G038082P00LogValue : QI := ⟨((422156400595 : Rat) / 274877906944), ((844312801191 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P00LogValue_exact : logI q11EdgeS000G038082P00LogArgument = q11EdgeS000G038082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P00LogArgument q11EdgeS000G038082P00LogK q11EdgeS000G038082P00LogPositive q11EdgeS000G038082P00LogValue q11EdgeS000G038082P00LogK_exact q11EdgeS000G038082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00LogArgument = N3.frac (454407280985615747670736166906847150517681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (454407280985615747670736166906847150517681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454407280985615747670736166906847150517680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P00LogPositive.lo = N3.frac (422156400595) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G038082P00LogPositive.hi = N3.frac (844312801191) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G038082P00LogValue.lo = N3.frac (422156400595) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G038082P00LogValue.hi = N3.frac (844312801191) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422156400595 : Int) * 274877906944 = (422156400595 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G038082P00LogPositive.lo = q11EdgeS000G038082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844312801191 : Int) * 549755813888 = (844312801191 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G038082P00LogPositive.hi = q11EdgeS000G038082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P00AtanMagnitude : Rat := ((673765885886896261959 : Rat) / 21137928012500000000)
def q11EdgeS000G038082P00AtanReduced : Rat := ((21137928012500000000 : Rat) / 673765885886896261959)
def q11EdgeS000G038082P00AtanRatio : Rat := ((21137928012500000000 : Rat) / 673765885886896261959)
def q11EdgeS000G038082P00AtanDown : Rat := ((34494767579 : Rat) / 1099511627776)
def q11EdgeS000G038082P00AtanUp : Rat := ((8623691895 : Rat) / 274877906944)
def q11EdgeS000G038082P00AtanIndex : Nat := 0
theorem q11EdgeS000G038082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P00AtanArgument = q11EdgeS000G038082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P00AtanArgument = N3.frac (673765885886896261959) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (673765885886896261959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673765885886896261959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P00AtanMagnitude = N3.frac (673765885886896261959) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673765885886896261959 : Int) * 21137928012500000000 = (673765885886896261959 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082P00AtanArgument = q11EdgeS000G038082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P00AtanMagnitude = q11EdgeS000G038082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P00AtanMagnitude = N3.frac (673765885886896261959) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (673765885886896261959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652627957874396261958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (673765885886896261959 : Int) = (21137928012500000000 : Int) * 1 * (673765885886896261959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P00AtanMagnitude) = N3.frac (21137928012500000000) (673765885886896261959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P00AtanReduced = N3.frac (21137928012500000000) (673765885886896261959) := rfl
  have hInt14 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 673765885886896261959 = (21137928012500000000 : Int) * 673765885886896261959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P00AtanMagnitude) = q11EdgeS000G038082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P00AtanIndex_exact : atIdx q11EdgeS000G038082P00AtanReduced = q11EdgeS000G038082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P00AtanReduced = N3.frac (21137928012500000000) (673765885886896261959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673765885886896261959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673765885886896261958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 673765885886896261959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504662461786896261958 rfl
  have hBridge13 : q11EdgeS000G038082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P00AtanIndex]
theorem q11EdgeS000G038082P00AtanRatio_exact : (q11EdgeS000G038082P00AtanReduced - (q11EdgeS000G038082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P00AtanReduced * ((q11EdgeS000G038082P00AtanIndex : Rat) / 4)) = q11EdgeS000G038082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P00AtanReduced = N3.frac (21137928012500000000) (673765885886896261959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 673765885886896261959) * (673765885886896261959 : Int) = (21137928012500000000 : Int) * 673765885886896261959 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P00AtanReduced - ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (673765885886896261959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673765885886896261959 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P00AtanReduced * ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P00AtanReduced * ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (673765885886896261959 : Int) = (21137928012500000000 : Int) * 673765885886896261959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P00AtanReduced - ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P00AtanReduced * ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (673765885886896261959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P00AtanRatio = N3.frac (21137928012500000000) (673765885886896261959) := rfl
  have hInt35 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673765885886896261959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 673765885886896261959 = (21137928012500000000 : Int) * 673765885886896261959 := rfl
  have hBridge38 : ((q11EdgeS000G038082P00AtanReduced - ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P00AtanReduced * ((q11EdgeS000G038082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P00AtanDown_exact : rdn q11EdgeS000G038082P00AtanRatio = q11EdgeS000G038082P00AtanDown := by
  have hBridge1 : q11EdgeS000G038082P00AtanRatio = N3.frac (21137928012500000000) (673765885886896261959) := rfl
  have hInt2 : 0 < (673765885886896261959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34494767579 : Int) * 673765885886896261959 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508260637240395772739 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((34494767579 : Int)+1) * 673765885886896261959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165505248646500489219 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P00AtanRatio) = N3.frac (34494767579) 1099511627776 := root129_rdn_cert (34494767579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34494767579 : Int) * 1099511627776 = (34494767579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P00AtanRatio) = q11EdgeS000G038082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P00AtanUp_exact : rup q11EdgeS000G038082P00AtanRatio = q11EdgeS000G038082P00AtanUp := by
  have hBridge1 : q11EdgeS000G038082P00AtanRatio = N3.frac (21137928012500000000) (673765885886896261959) := rfl
  have hInt2 : 0 < (673765885886896261959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34494767580 : Int)-1) * 673765885886896261959 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508260637240395772738 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (34494767580 : Int) * 673765885886896261959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165505248646500489220 rfl
  have hBridge5 : (rup q11EdgeS000G038082P00AtanRatio) = N3.frac (34494767580) 1099511627776 := root129_rup_cert (34494767580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P00AtanUp = N3.frac (8623691895) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34494767580 : Int) * 274877906944 = (8623691895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P00AtanRatio) = q11EdgeS000G038082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P00AtanH0 : Rat := ((8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G038082P00AtanH1 : Rat := ((2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G038082P00AtanH2 : Rat := ((1223564857112057234543411616506906701990981512449432702490169212622555397293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G038082P00AtanH3 : Rat := ((144577987754153292797862809193655812744463649999695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G038082P00AtanH4 : Rat := ((13287475014847957856076767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P00AtanP1 : Rat := ((1189888990329229521241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082P00AtanP2 : Rat := ((1415835809306713265123666150836578070180081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082P00AtanP3 : Rat := ((1684687441607932592911514321720052044481369588884297766284600521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082P00AtanP4 : Rat := ((2004591038915195728808867726434065400371579516168456841875993715422528530879769166561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082P00AtanP5 : Rat := ((2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082P00AtanP6 : Rat := ((2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082P00AtanH6_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 6 0 = q11EdgeS000G038082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P00AtanH5_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 5 1 = q11EdgeS000G038082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1189888990329229521241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH6)) = q11EdgeS000G038082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P00AtanDown ^ 2) 5 0 q11EdgeS000G038082P00AtanH6 q11EdgeS000G038082P00AtanH5 q11EdgeS000G038082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6181d7ce464a6a86 : q11EdgeS000G038082P00AtanH4 = N3.frac (13287475014847957856076767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanH4_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 4 2 = q11EdgeS000G038082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH4 = N3.frac (13287475014847957856076767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6181d7ce464a6a86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1189888990329229521241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1189888990329229521241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH5) = N3.frac (-1189888990329229521241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1189888990329229521241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287475014847957856076767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH5)) = N3.frac (13287475014847957856076767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287475014847957856076767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287475014847957856076767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH5)) = q11EdgeS000G038082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P00AtanDown ^ 2) 4 1 q11EdgeS000G038082P00AtanH5 q11EdgeS000G038082P00AtanH4 q11EdgeS000G038082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a445914e5d37d2c7 : q11EdgeS000G038082P00AtanH3 = N3.frac (144577987754153292797862809193655812744463649999695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanH3_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 3 3 = q11EdgeS000G038082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH3 = N3.frac (144577987754153292797862809193655812744463649999695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a445914e5d37d2c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P00AtanH4 = N3.frac (13287475014847957856076767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6181d7ce464a6a86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1189888990329229521241 : Int) * (13287475014847957856076767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15810620229442300614569892179458028781953107847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH4) = N3.frac (-15810620229442300614569892179458028781953107847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15810620229442300614569892179458028781953107847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144577987754153292797862809193655812744463649999695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH4)) = N3.frac (144577987754153292797862809193655812744463649999695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144577987754153292797862809193655812744463649999695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144577987754153292797862809193655812744463649999695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH4)) = q11EdgeS000G038082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P00AtanDown ^ 2) 3 2 q11EdgeS000G038082P00AtanH4 q11EdgeS000G038082P00AtanH3 q11EdgeS000G038082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f068dd560a0a2c7a : q11EdgeS000G038082P00AtanH2 = N3.frac (1223564857112057234543411616506906701990981512449432702490169212622555397293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanH2_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 2 4 = q11EdgeS000G038082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH2 = N3.frac (1223564857112057234543411616506906701990981512449432702490169212622555397293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f068dd560a0a2c7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P00AtanH3 = N3.frac (144577987754153292797862809193655812744463649999695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a445914e5d37d2c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1189888990329229521241 : Int) * (144577987754153292797862809193655812744463649999695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-172031755872621171562710301587165895492965617074247097620776974646021495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH3) = N3.frac (-172031755872621171562710301587165895492965617074247097620776974646021495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-172031755872621171562710301587165895492965617074247097620776974646021495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223564857112057234543411616506906701990981512449432702490169212622555397293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH3)) = N3.frac (1223564857112057234543411616506906701990981512449432702490169212622555397293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223564857112057234543411616506906701990981512449432702490169212622555397293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223564857112057234543411616506906701990981512449432702490169212622555397293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH3)) = q11EdgeS000G038082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P00AtanDown ^ 2) 2 3 q11EdgeS000G038082P00AtanH3 q11EdgeS000G038082P00AtanH2 q11EdgeS000G038082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f7a459932a58590 : q11EdgeS000G038082P00AtanH1 = N3.frac (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanH1_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 1 5 = q11EdgeS000G038082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH1 = N3.frac (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f7a459932a58590
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P00AtanH2 = N3.frac (1223564857112057234543411616506906701990981512449432702490169212622555397293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f068dd560a0a2c7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1189888990329229521241 : Int) * (1223564857112057234543411616506906701990981512449432702490169212622555397293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1455906352431393771747368336736988397389646767223473009282406739199434891284818351558774937400613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH2) = N3.frac (-1455906352431393771747368336736988397389646767223473009282406739199434891284818351558774937400613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1455906352431393771747368336736988397389646767223473009282406739199434891284818351558774937400613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH2)) = N3.frac (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH2)) = q11EdgeS000G038082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P00AtanDown ^ 2) 1 4 q11EdgeS000G038082P00AtanH2 q11EdgeS000G038082P00AtanH1 q11EdgeS000G038082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_432f610c5699c4d5 : q11EdgeS000G038082P00AtanH0 = N3.frac (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanH0_exact : hsum (-q11EdgeS000G038082P00AtanDown ^ 2) 0 6 = q11EdgeS000G038082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge8 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (-1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P00AtanH0 = N3.frac (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_432f610c5699c4d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P00AtanH1 = N3.frac (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f7a459932a58590
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1189888990329229521241 : Int) * (2465609120136219751394502702289095703968734076554710476279550650295464348385355016924962435474344667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2933801146505426492594746793434222942002615715322723312019643053782796822556644154492970921732530981381644179454631571747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH1) = N3.frac (-2933801146505426492594746793434222942002615715322723312019643053782796822556644154492970921732530981381644179454631571747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2933801146505426492594746793434222942002615715322723312019643053782796822556644154492970921732530981381644179454631571747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH1)) = N3.frac (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P00AtanDown ^ 2)) * q11EdgeS000G038082P00AtanH1)) = q11EdgeS000G038082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P00AtanDown ^ 2) 0 5 q11EdgeS000G038082P00AtanH1 q11EdgeS000G038082P00AtanH0 q11EdgeS000G038082P00AtanH1_exact hBridge33
theorem q11EdgeS000G038082P00AtanP0_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ae028865ce4a2b7 : q11EdgeS000G038082P00AtanP1 = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanP1_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP1 = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ae028865ce4a2b7
  have hBridge2 : q11EdgeS000G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge10 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1189888990329229521241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00AtanP0 * (q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1189888990329229521241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1189888990329229521241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P00AtanP0 * (q11EdgeS000G038082P00AtanDown ^ 2)) = q11EdgeS000G038082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00AtanDown ^ 2) 0 q11EdgeS000G038082P00AtanP0 q11EdgeS000G038082P00AtanP1 q11EdgeS000G038082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f501cb829d17b3f : q11EdgeS000G038082P00AtanP2 = N3.frac (1415835809306713265123666150836578070180081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanP2_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP2 = N3.frac (1415835809306713265123666150836578070180081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f501cb829d17b3f
  have hBridge2 : q11EdgeS000G038082P00AtanP1 = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ae028865ce4a2b7
  have hBridge3 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge10 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1189888990329229521241 : Int) * (1189888990329229521241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1415835809306713265123666150836578070180081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00AtanP1 * (q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (1415835809306713265123666150836578070180081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1415835809306713265123666150836578070180081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1415835809306713265123666150836578070180081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P00AtanP1 * (q11EdgeS000G038082P00AtanDown ^ 2)) = q11EdgeS000G038082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00AtanDown ^ 2) 1 q11EdgeS000G038082P00AtanP1 q11EdgeS000G038082P00AtanP2 q11EdgeS000G038082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da723eac1812a6d6 : q11EdgeS000G038082P00AtanP3 = N3.frac (1684687441607932592911514321720052044481369588884297766284600521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanP3_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP3 = N3.frac (1684687441607932592911514321720052044481369588884297766284600521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da723eac1812a6d6
  have hBridge2 : q11EdgeS000G038082P00AtanP2 = N3.frac (1415835809306713265123666150836578070180081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f501cb829d17b3f
  have hBridge3 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge10 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1415835809306713265123666150836578070180081 : Int) * (1189888990329229521241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1684687441607932592911514321720052044481369588884297766284600521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00AtanP2 * (q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (1684687441607932592911514321720052044481369588884297766284600521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1684687441607932592911514321720052044481369588884297766284600521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1684687441607932592911514321720052044481369588884297766284600521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P00AtanP2 * (q11EdgeS000G038082P00AtanDown ^ 2)) = q11EdgeS000G038082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00AtanDown ^ 2) 2 q11EdgeS000G038082P00AtanP2 q11EdgeS000G038082P00AtanP3 q11EdgeS000G038082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d6348b8234e1029 : q11EdgeS000G038082P00AtanP4 = N3.frac (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanP4_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP4 = N3.frac (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d6348b8234e1029
  have hBridge2 : q11EdgeS000G038082P00AtanP3 = N3.frac (1684687441607932592911514321720052044481369588884297766284600521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da723eac1812a6d6
  have hBridge3 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge10 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1684687441607932592911514321720052044481369588884297766284600521 : Int) * (1189888990329229521241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00AtanP3 * (q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P00AtanP3 * (q11EdgeS000G038082P00AtanDown ^ 2)) = q11EdgeS000G038082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00AtanDown ^ 2) 3 q11EdgeS000G038082P00AtanP3 q11EdgeS000G038082P00AtanP4 q11EdgeS000G038082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3713f25d0b6ab6a1 : q11EdgeS000G038082P00AtanP5 = N3.frac (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanP5_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP5 = N3.frac (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3713f25d0b6ab6a1
  have hBridge2 : q11EdgeS000G038082P00AtanP4 = N3.frac (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d6348b8234e1029
  have hBridge3 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge10 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2004591038915195728808867726434065400371579516168456841875993715422528530879769166561 : Int) * (1189888990329229521241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00AtanP4 * (q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P00AtanP4 * (q11EdgeS000G038082P00AtanDown ^ 2)) = q11EdgeS000G038082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00AtanDown ^ 2) 4 q11EdgeS000G038082P00AtanP4 q11EdgeS000G038082P00AtanP5 q11EdgeS000G038082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9207c8a2f2db18aa : q11EdgeS000G038082P00AtanP6 = N3.frac (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanP6_exact : (q11EdgeS000G038082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P00AtanP6 = N3.frac (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9207c8a2f2db18aa
  have hBridge2 : q11EdgeS000G038082P00AtanP5 = N3.frac (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3713f25d0b6ab6a1
  have hBridge3 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34494767579 : Int) * (34494767579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1189888990329229521241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P00AtanDown ^ 2) = (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanDown) := pow_two q11EdgeS000G038082P00AtanDown
  have hBridge10 : (q11EdgeS000G038082P00AtanDown ^ 2) = N3.frac (1189888990329229521241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2385240807317823489430746211845777973611267887115991889049519332047064148074396211279619550629471616422201 : Int) * (1189888990329229521241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P00AtanP5 * (q11EdgeS000G038082P00AtanDown ^ 2)) = N3.frac (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P00AtanP5 * (q11EdgeS000G038082P00AtanDown ^ 2)) = q11EdgeS000G038082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P00AtanDown ^ 2) 5 q11EdgeS000G038082P00AtanP5 q11EdgeS000G038082P00AtanP6 q11EdgeS000G038082P00AtanP5_exact hBridge19
def q11EdgeS000G038082P00AtanSeries : QI := ⟨((4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Rat) / (45045 * 2 ^ 520)), ((4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082P00AtanShifted : QI := ⟨((4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Rat) / (45045 * 2 ^ 520)), ((4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082P00AtanPositive : QI := ⟨((4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G038082P00AtanValue : QI := ⟨((846312684557 : Rat) / 549755813888), ((423156342279 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5fc42228fb2dc0d7 : q11EdgeS000G038082P00AtanSeries.lo = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_497cea278a19198d : q11EdgeS000G038082P00AtanSeries.hi = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanSeries_exact : atser q11EdgeS000G038082P00AtanRatio = q11EdgeS000G038082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P00AtanRatio q11EdgeS000G038082P00AtanDown q11EdgeS000G038082P00AtanUp q11EdgeS000G038082P00AtanH0 q11EdgeS000G038082P00AtanP6 q11EdgeS000G038082P00AtanSeries
    q11EdgeS000G038082P00AtanDown_exact q11EdgeS000G038082P00AtanUp_exact q11EdgeS000G038082P00AtanH0_exact q11EdgeS000G038082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00AtanDown = N3.frac (34494767579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P00AtanUp = N3.frac (8623691895) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G038082P00AtanH0 = N3.frac (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_432f610c5699c4d5
  have hBridge7 : q11EdgeS000G038082P00AtanP6 = N3.frac (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9207c8a2f2db18aa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34494767579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34494767579 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34494767579 : Int) * (8944562026424632836665165184197001921610427956437936748646215027359561213465798095237228178193945054944022846706115432976093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (308540588197466966061176342474518305034568089740050564882854130266825190121925910360949092874989730655390452952393397578455280298488847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanH0) = N3.frac (308540588197466966061176342474518305034568089740050564882854130266825190121925910360949092874989730655390452952393397578455280298488847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34494767579 : Int) * (2838171775911481289874769641710927387735918043999102460027520259861568231848482790649482111372489274532644661926469628553471441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) = N3.frac (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) / (13 : Rat)) = N3.frac (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((308540588197466966061176342474518305034568089740050564882854130266825190121925910360949092874989730655390452952393397578455280298488847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanH0) - ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) / (13 : Rat))) = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((308540588197466966061176342474518305034568089740050564882854130266825190121925910360949092874989730655390452952393397578455280298488847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (97902075759344217971837304806983544144496107957941335043256449307638478872063399407235199888512210219673901461348600224954459330909211339 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4849034885123032926194791246082954240242438293788834466999192918230748886614943818906961661107913348988266529193806028873530242080516497167501034080144911537571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanH0) + ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) / (13 : Rat))) = N3.frac (4849034885123032926194791246082954240242438293788834466999192918230748886614943818906961661107913348988266529193806028873530242080516497167501034080144911537571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8623691895 : Int) * 1099511627776 - (34494767579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082P00AtanUp - q11EdgeS000G038082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4849034885123032926194791246082954240242438293788834466999192918230748886614943818906961661107913348988266529193806028873530242080516497167501034080144911537571 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanH0) + ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P00AtanUp - q11EdgeS000G038082P00AtanDown)) = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P00AtanSeries.lo = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fc42228fb2dc0d7
  have hBridge52 : q11EdgeS000G038082P00AtanSeries.hi = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497cea278a19198d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanH0) - ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) / (13 : Rat))) = q11EdgeS000G038082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanH0) + ((q11EdgeS000G038082P00AtanDown * q11EdgeS000G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P00AtanUp - q11EdgeS000G038082P00AtanDown)) = q11EdgeS000G038082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0dda743d5c00e1fc : q11EdgeS000G038082P00AtanShifted.lo = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d7e8547d80a33b4 : q11EdgeS000G038082P00AtanShifted.hi = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanShifted_exact : atanS q11EdgeS000G038082P00AtanReduced = q11EdgeS000G038082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P00AtanReduced q11EdgeS000G038082P00AtanRatio q11EdgeS000G038082P00AtanIndex q11EdgeS000G038082P00AtanSeries q11EdgeS000G038082P00AtanShifted
    q11EdgeS000G038082P00AtanIndex_exact q11EdgeS000G038082P00AtanRatio_exact q11EdgeS000G038082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00AtanSeries.lo = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fc42228fb2dc0d7
  have hBridge5 : q11EdgeS000G038082P00AtanSeries.hi = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497cea278a19198d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P00AtanSeries.lo) = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P00AtanSeries.hi) = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P00AtanShifted.lo = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dda743d5c00e1fc
  have hBridge17 : q11EdgeS000G038082P00AtanShifted.hi = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d7e8547d80a33b4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P00AtanSeries.lo) = q11EdgeS000G038082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P00AtanSeries.hi) = q11EdgeS000G038082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90ba84861e376a24 : q11EdgeS000G038082P00AtanPositive.lo = N3.frac (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d7d36ca34750fa2 : q11EdgeS000G038082P00AtanPositive.hi = N3.frac (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P00AtanPositive_exact : atanP q11EdgeS000G038082P00AtanMagnitude = q11EdgeS000G038082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P00AtanMagnitude q11EdgeS000G038082P00AtanReduced q11EdgeS000G038082P00AtanShifted q11EdgeS000G038082P00AtanPositive
    q11EdgeS000G038082P00AtanReduced_exact q11EdgeS000G038082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00AtanMagnitude = N3.frac (673765885886896261959) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (673765885886896261959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652627957874396261958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P00AtanShifted.lo = N3.frac (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dda743d5c00e1fc
  have hBridge24 : q11EdgeS000G038082P00AtanShifted.hi = N3.frac (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d7e8547d80a33b4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4849034885263652089643775116145538287458471470031280070335536543721199611861268688882098003466232537400761525034700432985894003408841951231974574891766752515491 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P00AtanShifted.hi) = N3.frac (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4849034885123032925516329861070698809697605771476438506077834890082215434765176625205027002524513991096126593966416412051190104953370697608566630916944076958301 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P00AtanShifted.lo) = N3.frac (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P00AtanPositive.lo = N3.frac (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90ba84861e376a24
  have hBridge46 : q11EdgeS000G038082P00AtanPositive.hi = N3.frac (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7d36ca34750fa2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P00AtanShifted.hi) = q11EdgeS000G038082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P00AtanShifted.lo) = q11EdgeS000G038082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P00AtanValue_exact : atanI q11EdgeS000G038082P00AtanArgument = q11EdgeS000G038082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P00AtanArgument q11EdgeS000G038082P00AtanMagnitude q11EdgeS000G038082P00AtanPositive q11EdgeS000G038082P00AtanValue
    q11EdgeS000G038082P00AtanMagnitude_exact q11EdgeS000G038082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00AtanArgument = N3.frac (673765885886896261959) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (673765885886896261959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673765885886896261959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P00AtanPositive.lo = N3.frac (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90ba84861e376a24
  have hBridge10 : q11EdgeS000G038082P00AtanPositive.hi = N3.frac (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7d36ca34750fa2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692625369114 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 420852811715957562942332863189468876394970037862379316205706546864215037034697606752302162559931113354173210696676078812290511453419406563243935108797446080112748749737951232 rfl
  have hInt13 : (4539786595103421939826766593993765682912328681049033320489918820686520813728380365600111349080797925135119912527857735257284376046947449979858739341177266772966335905657718057 : Int) * 1099511627776 < ((1692625369114 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2528144786937676647752549734682515199837002781417817752639790646653591900146273699742035863616475941823060603033842789159913314968768744038499735396471392319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P00AtanPositive.lo) = N3.frac (1692625369114) 1099511627776 := root129_rdn_cert (1692625369114 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692625369116 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 420852842156609817970410355065091581017032406866698166196025582042527516562712243635007154063796624218060200504173704935927087485596728745952759863960921785878453218101428223 rfl
  have hInt17 : (4539786595106104037545968774504788208018553980927943289017473445937840167928963367308611314418209559360474806757789987607273021206135613579809784260161503797436350339727030999 : Int) * 1099511627776 ≤ (1692625369116 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2528144756497024392724472242806892495214940412413498902649471611475279420618259062859330872112610430959173613226345163036276738936591421855790910641307916614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G038082P00AtanPositive.hi) = N3.frac (1692625369116) 1099511627776 := root129_rup_cert (1692625369116 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P00AtanValue.lo = N3.frac (846312684557) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082P00AtanValue.hi = N3.frac (423156342279) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692625369114 : Int) * 549755813888 = (846312684557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P00AtanPositive.lo) = q11EdgeS000G038082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692625369116 : Int) * 274877906944 = (423156342279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P00AtanPositive.hi) = q11EdgeS000G038082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P00 : EV := ⟨⟨((-108837577967 : Rat) / 274877906944), ((-435350311865 : Rat) / 1099511627776)⟩, ⟨((422156400595 : Rat) / 549755813888), ((844312801191 : Rat) / 1099511627776)⟩, ⟨((846312684557 : Rat) / 549755813888), ((423156342279 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G038082P00AtU_exact : edge q11EdgeS000G038082P00U q11EdgeS000G038082Y = q11EdgeS000G038082P00 := by
  refine q11Edge082_exact q11EdgeS000G038082P00U q11EdgeS000G038082Y q11EdgeS000G038082P00LogArgument q11EdgeS000G038082P00AtanArgument q11EdgeS000G038082P00LogValue q11EdgeS000G038082P00AtanValue q11EdgeS000G038082P00
    q11EdgeS000G038082P00LogArgument_exact q11EdgeS000G038082P00AtanArgument_exact q11EdgeS000G038082P00LogValue_exact q11EdgeS000G038082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P00U = N3.frac (673765885886896261959) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (673765885886896261959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673765885886896261959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P00LogValue.lo = N3.frac (422156400595) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G038082P00LogValue.hi = N3.frac (844312801191) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422156400595 : Int) * (549755813888 : Int) = (422156400595 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) = N3.frac (422156400595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844312801191 : Int) * (1099511627776 : Int) = (844312801191 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) = N3.frac (844312801191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P00AtanValue.lo = N3.frac (846312684557) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082P00AtanValue.hi = N3.frac (423156342279) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422156400595 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127599413293 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127599413293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673765885886896261959 : Int) * (-127599413293 : Int) * (171948582189965049456534487040000 : Int) = (-85972131736006351982723234820987 : Int) * 312772648958280205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) - (1 : Rat))) = N3.frac (-85972131736006351982723234820987) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (846312684557 : Int) * (1074678638687281559103340544 : Int) = (111808103763946790331015625 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.lo) = N3.frac (111808103763946790331015625) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-85972131736006351982723234820987 : Int) * 1074678638687281559103340544 + (111808103763946790331015625 : Int) * 171948582189965049456534487040000) * (171948582189965049456534487040000 : Int) = (-68082835133774865529760734820987 : Int) * 171948582189965049456534487040000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.lo)) = N3.frac (-68082835133774865529760734820987) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844312801191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255198826585 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255198826585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68779432875986019782613794816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673765885886896261959 : Int) * (-255198826585 : Int) * (68779432875986019782613794816000 : Int) = (-34388852694267787615911914676003 : Int) * 312772648958280205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) - (1 : Rat))) = N3.frac (-34388852694267787615911914676003) (68779432875986019782613794816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (423156342279 : Int) * (537339319343640779551670272 : Int) = (55904051882039451190546875 : Int) * 62554529791656041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.hi) = N3.frac (55904051882039451190546875) (537339319343640779551670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68779432875986019782613794816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68779432875986019782613794816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-34388852694267787615911914676003 : Int) * 537339319343640779551670272 + (55904051882039451190546875 : Int) * 68779432875986019782613794816000) * (68779432875986019782613794816000 : Int) = (-27233134053366737863521914676003 : Int) * 68779432875986019782613794816000 * 537339319343640779551670272 := rfl
  have hBridge77 : ((q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.hi)) = N3.frac (-27233134053366737863521914676003) (68779432875986019782613794816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171948582189965049456534487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-435350311868 : Int) * 171948582189965049456534487040000 ≤ (-68082835133774865529760734820987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119869586779594728528103853785088 rfl
  have hInt80 : (-68082835133774865529760734820987 : Int) * 1099511627776 < ((-435350311868 : Int)+1) * 171948582189965049456534487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52078995410370320928430633254911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.lo))) = N3.frac (-435350311868) 1099511627776 := root129_rdn_cert (-435350311868 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68779432875986019782613794816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-435350311865 : Int)-1) * 68779432875986019782613794816000 < (-27233134053366737863521914676003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67848213200888160119091911196671 rfl
  have hInt84 : (-27233134053366737863521914676003 : Int) * 1099511627776 ≤ (-435350311865 : Int) * 68779432875986019782613794816000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 931219675097859663521883619328 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.hi))) = N3.frac (-435350311865) 1099511627776 := root129_rup_cert (-435350311865 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P00.g.lo = N3.frac (-108837577967) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-435350311868 : Int) * 274877906944 = (-108837577967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.lo))) = q11EdgeS000G038082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P00.g.hi = N3.frac (-435350311865) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-435350311865 : Int) * 1099511627776 = (-435350311865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P00AtanValue.hi))) = q11EdgeS000G038082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P00.l.lo = N3.frac (422156400595) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422156400595 : Int) * 549755813888 = (422156400595 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.lo) = q11EdgeS000G038082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P00.l.hi = N3.frac (844312801191) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844312801191 : Int) * 1099511627776 = (844312801191 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P00LogValue.hi) = q11EdgeS000G038082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P00.a.lo = N3.frac (846312684557) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846312684557 : Int) * 549755813888 = (846312684557 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082P00AtanValue.lo = q11EdgeS000G038082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P00.a.hi = N3.frac (423156342279) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423156342279 : Int) * 274877906944 = (423156342279 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G038082P00AtanValue.hi = q11EdgeS000G038082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P00_exact : edge (q11EdgeS000G038082X - pinnedEdge 0) q11EdgeS000G038082Y = q11EdgeS000G038082P00 := by
  rw [q11EdgeS000G038082P00U_exact]
  exact q11EdgeS000G038082P00AtU_exact

end Li2Lean.P0.Q11Data
end
