/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082F02U : Rat := ((1534994598044668650869 : Rat) / 313242445333504405000)
def q11EdgeS001G023082F02LogArgument : Rat := ((2357425121518010895276127549694456614455161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082F02AtanArgument : Rat := ((1534994598044668650869 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082F02U_exact : q11EdgeS001G023082X + frequencyEdge 2 = q11EdgeS001G023082F02U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 2 + (5 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (1534994598044668650869 : Int) * 313242445333504405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G023082X + frequencyEdge 2) = N3.frac (1534994598044668650869) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082F02U = N3.frac (1534994598044668650869) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1534994598044668650869 : Int) * 313242445333504405000 = (1534994598044668650869 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X + frequencyEdge 2) = q11EdgeS001G023082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082F02LogArgument_exact : q11EdgeS001G023082F02U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082F02LogArgument := by
  have hBridge1 : q11EdgeS001G023082F02U = N3.frac (1534994598044668650869) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1534994598044668650869 : Int) * (1534994598044668650869 : Int) * (98120829558513495592165638154404025000000 : Int) = (2356208416026313879569721299694456614455161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082F02U * q11EdgeS001G023082F02U) = N3.frac (2356208416026313879569721299694456614455161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02U ^ 2) = (q11EdgeS001G023082F02U * q11EdgeS001G023082F02U) := pow_two q11EdgeS001G023082F02U
  have hBridge8 : (q11EdgeS001G023082F02U ^ 2) = N3.frac (2356208416026313879569721299694456614455161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2356208416026313879569721299694456614455161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (2357425121518010895276127549694456614455161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082F02U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (2357425121518010895276127549694456614455161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082F02LogArgument = N3.frac (2357425121518010895276127549694456614455161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2357425121518010895276127549694456614455161 : Int) * 98120829558513495592165638154404025000000 = (2357425121518010895276127549694456614455161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082F02U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082F02AtanArgument_exact : q11EdgeS001G023082F02U / q11EdgeS001G023082Y = q11EdgeS001G023082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G023082F02U = N3.frac (1534994598044668650869) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1534994598044668650869 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (1534994598044668650869 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082F02U / q11EdgeS001G023082Y) = N3.frac (1534994598044668650869) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082F02AtanArgument = N3.frac (1534994598044668650869) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534994598044668650869 : Int) * 34881305762500000000 = (1534994598044668650869 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082F02U / q11EdgeS001G023082Y) = q11EdgeS001G023082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082F02LogK : Int := 5
def q11EdgeS001G023082F02LogDown : Rat := ((825517994109 : Rat) / 1099511627776)
def q11EdgeS001G023082F02LogUp : Rat := ((412758997055 : Rat) / 549755813888)
def q11EdgeS001G023082F02LogY : Rat := ((-273993633667 : Rat) / 1925029621885)
theorem q11EdgeS001G023082F02LogK_exact : logRed q11EdgeS001G023082F02LogArgument = q11EdgeS001G023082F02LogK := by
  have hBridge1 : q11EdgeS001G023082F02LogArgument = N3.frac (2357425121518010895276127549694456614455161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23136127496159181547049527693382688165559 : Int) * 2357425121518010895276127549694456614455161 + (555862485259195598527406153227569016175574 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082F02LogArgument.num = (2357425121518010895276127549694456614455161 : Int) ∧ q11EdgeS001G023082F02LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (-23136127496159181547049527693382688165559) (555862485259195598527406153227569016175574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2357425121518010895276127549694456614455161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2357425121518010895276127549694456614455161 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2357425121518010895276127549694456614455161 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1569933272936215929474650210470464400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2357425121518010895276127549694456614455161 : Int) * 1 * (1569933272936215929474650210470464400000000 : Int) = (2357425121518010895276127549694456614455161 : Int) * 98120829558513495592165638154404025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082F02LogArgument / pow2z (4 : Int)) = N3.frac (2357425121518010895276127549694456614455161) (1569933272936215929474650210470464400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1569933272936215929474650210470464400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569933272936215929474650210470464399999999 rfl
  have hInt41 : (4 : Int) * 1569933272936215929474650210470464400000000 < (2357425121518010895276127549694456614455161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792542272809168967929781807201512243365482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G023082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2357425121518010895276127549694456614455161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G023082F02LogDown_exact : rdn (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK) = q11EdgeS001G023082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogArgument = N3.frac (2357425121518010895276127549694456614455161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139866545872431858949300420940928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2357425121518010895276127549694456614455161 : Int) * 1 * (3139866545872431858949300420940928800000000 : Int) = (2357425121518010895276127549694456614455161 : Int) * 98120829558513495592165638154404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK) = N3.frac (2357425121518010895276127549694456614455161) (3139866545872431858949300420940928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139866545872431858949300420940928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825517994109 : Int) * 3139866545872431858949300420940928800000000 ≤ (2357425121518010895276127549694456614455161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1738381965145567334365442248015683274151936 rfl
  have hInt18 : (2357425121518010895276127549694456614455161 : Int) * 1099511627776 < ((825517994109 : Int)+1) * 3139866545872431858949300420940928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401484580726864524583858172925245525848063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK)) = N3.frac (825517994109) 1099511627776 := root129_rdn_cert (825517994109 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F02LogDown = N3.frac (825517994109) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825517994109 : Int) * 1099511627776 = (825517994109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK)) = q11EdgeS001G023082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F02LogUp_exact : rup (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK) = q11EdgeS001G023082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogArgument = N3.frac (2357425121518010895276127549694456614455161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139866545872431858949300420940928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2357425121518010895276127549694456614455161 : Int) * 1 * (3139866545872431858949300420940928800000000 : Int) = (2357425121518010895276127549694456614455161 : Int) * 98120829558513495592165638154404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK) = N3.frac (2357425121518010895276127549694456614455161) (3139866545872431858949300420940928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139866545872431858949300420940928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825517994110 : Int)-1) * 3139866545872431858949300420940928800000000 < (2357425121518010895276127549694456614455161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738381965145567334365442248015683274151935 rfl
  have hInt18 : (2357425121518010895276127549694456614455161 : Int) * 1099511627776 ≤ (825517994110 : Int) * 3139866545872431858949300420940928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1401484580726864524583858172925245525848064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK)) = N3.frac (825517994110) 1099511627776 := root129_rup_cert (825517994110 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F02LogUp = N3.frac (412758997055) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825517994110 : Int) * 549755813888 = (412758997055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082F02LogArgument / pow2z q11EdgeS001G023082F02LogK)) = q11EdgeS001G023082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F02LogY_exact : logCoordinate q11EdgeS001G023082F02LogDown = q11EdgeS001G023082F02LogY := by
  have hBridge1 : q11EdgeS001G023082F02LogDown = N3.frac (825517994109) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825517994109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273993633667 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082F02LogDown - (1 : Rat)) = N3.frac (-273993633667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825517994109 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925029621885 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082F02LogDown + (1 : Rat)) = N3.frac (1925029621885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273993633667 : Int) * 1099511627776 * (1925029621885 : Int) = (-273993633667 : Int) * 1099511627776 * (1925029621885 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082F02LogDown - (1 : Rat)) / (q11EdgeS001G023082F02LogDown + (1 : Rat))) = N3.frac (-273993633667) (1925029621885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082F02LogDown = ((q11EdgeS001G023082F02LogDown - (1 : Rat)) / (q11EdgeS001G023082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082F02LogDown = N3.frac (-273993633667) (1925029621885) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt23 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273993633667 : Int) * 1925029621885 = (-273993633667 : Int) * 1925029621885 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082F02LogDown = q11EdgeS001G023082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082F02LogH0 : Rat := ((487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612 : Rat) / 484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125)
def q11EdgeS001G023082F02LogH1 : Rat := ((44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383 : Rat) / 130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125)
def q11EdgeS001G023082F02LogH2 : Rat := ((7156922091358414573357932441391237433164067841780141368314921485180928847072 : Rat) / 35266124379994742218135053040319717810866094583034960874660046886142773078125)
def q11EdgeS001G023082F02LogH3 : Rat := ((1381294079251285955662642614449617200182005949637023 : Rat) / 9516623796350667001105225051929090364625675565133125)
def q11EdgeS001G023082F02LogH4 : Rat := ((41438782098092182543287476 : Rat) / 366868165468335901024369275)
def q11EdgeS001G023082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F02LogP1 : Rat := ((75072511290046195866889 : Rat) / 3705739045134706070953225)
def q11EdgeS001G023082F02LogP2 : Rat := ((5635881951394113543577153713411737626206538321 : Rat) / 13732501870635883118477958227891905288060137900625)
def q11EdgeS001G023082F02LogP3 : Rat := ((423099811425402174692166499173405339655754408660520574172298393553369 : Rat) / 50889068369400782421551303088484441285521060004379452921587369244073265625)
def q11EdgeS001G023082F02LogP4 : Rat := ((31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041 : Rat) / 188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625)
def q11EdgeS001G023082F02LogP5 : Rat := ((2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449 : Rat) / 698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625)
def q11EdgeS001G023082F02LogP6 : Rat := ((179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161 : Rat) / 2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625)
theorem q11EdgeS001G023082F02LogH6_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 6 0 = q11EdgeS001G023082F02LogH6 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082F02LogH5_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 5 1 = q11EdgeS001G023082F02LogH5 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75072511290046195866889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3705739045134706070953225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH6)) = q11EdgeS001G023082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 5 0 q11EdgeS001G023082F02LogH6 q11EdgeS001G023082F02LogH5 q11EdgeS001G023082F02LogH6_exact hBridge32
theorem q11EdgeS001G023082F02LogH4_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 4 2 = q11EdgeS001G023082F02LogH4 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH4 = N3.frac (41438782098092182543287476) (366868165468335901024369275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40763129496481766780485475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75072511290046195866889 : Int) * (1 : Int) * (40763129496481766780485475 : Int) = (75072511290046195866889 : Int) * 3705739045134706070953225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH5) = N3.frac (75072511290046195866889) (40763129496481766780485475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40763129496481766780485475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366868165468335901024369275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40763129496481766780485475 + (75072511290046195866889 : Int) * 9) * (366868165468335901024369275 : Int) = (41438782098092182543287476 : Int) * 9 * 40763129496481766780485475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH5)) = N3.frac (41438782098092182543287476) (366868165468335901024369275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366868165468335901024369275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366868165468335901024369275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41438782098092182543287476 : Int) * 366868165468335901024369275 = (41438782098092182543287476 : Int) * 366868165468335901024369275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH5)) = q11EdgeS001G023082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 4 1 q11EdgeS001G023082F02LogH5 q11EdgeS001G023082F02LogH4 q11EdgeS001G023082F02LogH5_exact hBridge32
theorem q11EdgeS001G023082F02LogH3_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 3 3 = q11EdgeS001G023082F02LogH3 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH3 = N3.frac (1381294079251285955662642614449617200182005949637023) (9516623796350667001105225051929090364625675565133125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F02LogH4 = N3.frac (41438782098092182543287476) (366868165468335901024369275) := rfl
  have hInt19 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366868165468335901024369275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1359517685192952428729317864561298623517953652161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75072511290046195866889 : Int) * (41438782098092182543287476 : Int) * (1359517685192952428729317864561298623517953652161875 : Int) = (3110913436904789561903535698331225237721756782164 : Int) * 3705739045134706070953225 * 366868165468335901024369275 := rfl
  have hBridge23 : ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH4) = N3.frac (3110913436904789561903535698331225237721756782164) (1359517685192952428729317864561298623517953652161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1359517685192952428729317864561298623517953652161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9516623796350667001105225051929090364625675565133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1359517685192952428729317864561298623517953652161875 + (3110913436904789561903535698331225237721756782164 : Int) * 7) * (9516623796350667001105225051929090364625675565133125 : Int) = (1381294079251285955662642614449617200182005949637023 : Int) * 7 * 1359517685192952428729317864561298623517953652161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH4)) = N3.frac (1381294079251285955662642614449617200182005949637023) (9516623796350667001105225051929090364625675565133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9516623796350667001105225051929090364625675565133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9516623796350667001105225051929090364625675565133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1381294079251285955662642614449617200182005949637023 : Int) * 9516623796350667001105225051929090364625675565133125 = (1381294079251285955662642614449617200182005949637023 : Int) * 9516623796350667001105225051929090364625675565133125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH4)) = q11EdgeS001G023082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 3 2 q11EdgeS001G023082F02LogH4 q11EdgeS001G023082F02LogH3 q11EdgeS001G023082F02LogH4_exact hBridge32
theorem q11EdgeS001G023082F02LogH2_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 2 4 = q11EdgeS001G023082F02LogH2 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH2 = N3.frac (7156922091358414573357932441391237433164067841780141368314921485180928847072) (35266124379994742218135053040319717810866094583034960874660046886142773078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F02LogH3 = N3.frac (1381294079251285955662642614449617200182005949637023) (9516623796350667001105225051929090364625675565133125) := rfl
  have hInt19 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9516623796350667001105225051929090364625675565133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75072511290046195866889 : Int) * (1381294079251285955662642614449617200182005949637023 : Int) * (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) = (103697215359466129730921833327293870990848925173149193382912107952374231447 : Int) * 3705739045134706070953225 * 9516623796350667001105225051929090364625675565133125 := rfl
  have hBridge23 : ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH3) = N3.frac (103697215359466129730921833327293870990848925173149193382912107952374231447) (35266124379994742218135053040319717810866094583034960874660046886142773078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35266124379994742218135053040319717810866094583034960874660046886142773078125 + (103697215359466129730921833327293870990848925173149193382912107952374231447 : Int) * 5) * (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) = (7156922091358414573357932441391237433164067841780141368314921485180928847072 : Int) * 5 * 35266124379994742218135053040319717810866094583034960874660046886142773078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH3)) = N3.frac (7156922091358414573357932441391237433164067841780141368314921485180928847072) (35266124379994742218135053040319717810866094583034960874660046886142773078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7156922091358414573357932441391237433164067841780141368314921485180928847072 : Int) * 35266124379994742218135053040319717810866094583034960874660046886142773078125 = (7156922091358414573357932441391237433164067841780141368314921485180928847072 : Int) * 35266124379994742218135053040319717810866094583034960874660046886142773078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH3)) = q11EdgeS001G023082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 2 3 q11EdgeS001G023082F02LogH3 q11EdgeS001G023082F02LogH2 q11EdgeS001G023082F02LogH3_exact hBridge32
theorem q11EdgeS001G023082F02LogH1_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 1 5 = q11EdgeS001G023082F02LogH1 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH1 = N3.frac (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383) (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F02LogH2 = N3.frac (7156922091358414573357932441391237433164067841780141368314921485180928847072) (35266124379994742218135053040319717810866094583034960874660046886142773078125) := rfl
  have hInt19 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35266124379994742218135053040319717810866094583034960874660046886142773078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75072511290046195866889 : Int) * (7156922091358414573357932441391237433164067841780141368314921485180928847072 : Int) * (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) = (537288114505485609715181253234221856281094867872799037882734632395163126999661307817980718349399008 : Int) * 3705739045134706070953225 * 35266124379994742218135053040319717810866094583034960874660046886142773078125 := rfl
  have hBridge23 : ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH2) = N3.frac (537288114505485609715181253234221856281094867872799037882734632395163126999661307817980718349399008) (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 + (537288114505485609715181253234221856281094867872799037882734632395163126999661307817980718349399008 : Int) * 3) * (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) = (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383 : Int) * 3 * 130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH2)) = N3.frac (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383) (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383 : Int) * 130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 = (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383 : Int) * 130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH2)) = q11EdgeS001G023082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 1 4 q11EdgeS001G023082F02LogH2 q11EdgeS001G023082F02LogH1 q11EdgeS001G023082F02LogH2_exact hBridge32
theorem q11EdgeS001G023082F02LogH0_exact : hsum (q11EdgeS001G023082F02LogY ^ 2) 0 6 = q11EdgeS001G023082F02LogH0 := by
  have hBridge1 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt2 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge6 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge8 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F02LogH0 = N3.frac (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612) (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F02LogH1 = N3.frac (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383) (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125) := rfl
  have hInt19 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75072511290046195866889 : Int) * (44099639476346650338191782217116649006378834410267861378238350668546050367659161809126136247064633383 : Int) * (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) = (3310670682475000816542687088202754998182597926296758925988277247814466217039800133289509760591293622420458669890740653755487 : Int) * 3705739045134706070953225 * 130687054085523494185429802891647281450293218627185187021066848108452661721978501503924466586145703125 := rfl
  have hBridge23 : ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH1) = N3.frac (3310670682475000816542687088202754998182597926296758925988277247814466217039800133289509760591293622420458669890740653755487) (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 + (3310670682475000816542687088202754998182597926296758925988277247814466217039800133289509760591293622420458669890740653755487 : Int) * 1) * (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) = (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612 : Int) * 1 * 484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH1)) = N3.frac (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612) (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612 : Int) * 484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 = (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612 : Int) * 484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F02LogY ^ 2) * q11EdgeS001G023082F02LogH1)) = q11EdgeS001G023082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 0 5 q11EdgeS001G023082F02LogH1 q11EdgeS001G023082F02LogH0 q11EdgeS001G023082F02LogH1_exact hBridge32
theorem q11EdgeS001G023082F02LogP0_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F02LogP0 := by
  have hBridge1 : q11EdgeS001G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082F02LogP1_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F02LogP1 := by
  have hBridge1 : q11EdgeS001G023082F02LogP1 = N3.frac (75072511290046195866889) (3705739045134706070953225) := rfl
  have hBridge2 : q11EdgeS001G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt4 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge8 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge10 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75072511290046195866889 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1 * 3705739045134706070953225 := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogP0 * (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75072511290046195866889 : Int) * 3705739045134706070953225 = (75072511290046195866889 : Int) * 3705739045134706070953225 := rfl
  have hBridge19 : (q11EdgeS001G023082F02LogP0 * (q11EdgeS001G023082F02LogY ^ 2)) = q11EdgeS001G023082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 0 q11EdgeS001G023082F02LogP0 q11EdgeS001G023082F02LogP1 q11EdgeS001G023082F02LogP0_exact hBridge19
theorem q11EdgeS001G023082F02LogP2_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F02LogP2 := by
  have hBridge1 : q11EdgeS001G023082F02LogP2 = N3.frac (5635881951394113543577153713411737626206538321) (13732501870635883118477958227891905288060137900625) := rfl
  have hBridge2 : q11EdgeS001G023082F02LogP1 = N3.frac (75072511290046195866889) (3705739045134706070953225) := rfl
  have hBridge3 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt4 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge8 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge10 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge9.trans hBridge8
  have hInt11 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13732501870635883118477958227891905288060137900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75072511290046195866889 : Int) * (75072511290046195866889 : Int) * (13732501870635883118477958227891905288060137900625 : Int) = (5635881951394113543577153713411737626206538321 : Int) * 3705739045134706070953225 * 3705739045134706070953225 := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogP1 * (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (5635881951394113543577153713411737626206538321) (13732501870635883118477958227891905288060137900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13732501870635883118477958227891905288060137900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13732501870635883118477958227891905288060137900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5635881951394113543577153713411737626206538321 : Int) * 13732501870635883118477958227891905288060137900625 = (5635881951394113543577153713411737626206538321 : Int) * 13732501870635883118477958227891905288060137900625 := rfl
  have hBridge19 : (q11EdgeS001G023082F02LogP1 * (q11EdgeS001G023082F02LogY ^ 2)) = q11EdgeS001G023082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 1 q11EdgeS001G023082F02LogP1 q11EdgeS001G023082F02LogP2 q11EdgeS001G023082F02LogP1_exact hBridge19
theorem q11EdgeS001G023082F02LogP3_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F02LogP3 := by
  have hBridge1 : q11EdgeS001G023082F02LogP3 = N3.frac (423099811425402174692166499173405339655754408660520574172298393553369) (50889068369400782421551303088484441285521060004379452921587369244073265625) := rfl
  have hBridge2 : q11EdgeS001G023082F02LogP2 = N3.frac (5635881951394113543577153713411737626206538321) (13732501870635883118477958227891905288060137900625) := rfl
  have hBridge3 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt4 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge8 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge10 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge9.trans hBridge8
  have hInt11 : (13732501870635883118477958227891905288060137900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50889068369400782421551303088484441285521060004379452921587369244073265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5635881951394113543577153713411737626206538321 : Int) * (75072511290046195866889 : Int) * (50889068369400782421551303088484441285521060004379452921587369244073265625 : Int) = (423099811425402174692166499173405339655754408660520574172298393553369 : Int) * 13732501870635883118477958227891905288060137900625 * 3705739045134706070953225 := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogP2 * (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (423099811425402174692166499173405339655754408660520574172298393553369) (50889068369400782421551303088484441285521060004379452921587369244073265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50889068369400782421551303088484441285521060004379452921587369244073265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50889068369400782421551303088484441285521060004379452921587369244073265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (423099811425402174692166499173405339655754408660520574172298393553369 : Int) * 50889068369400782421551303088484441285521060004379452921587369244073265625 = (423099811425402174692166499173405339655754408660520574172298393553369 : Int) * 50889068369400782421551303088484441285521060004379452921587369244073265625 := rfl
  have hBridge19 : (q11EdgeS001G023082F02LogP2 * (q11EdgeS001G023082F02LogY ^ 2)) = q11EdgeS001G023082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 2 q11EdgeS001G023082F02LogP2 q11EdgeS001G023082F02LogP3 q11EdgeS001G023082F02LogP2_exact hBridge19
theorem q11EdgeS001G023082F02LogP4_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F02LogP4 := by
  have hBridge1 : q11EdgeS001G023082F02LogP4 = N3.frac (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041) (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625) := rfl
  have hBridge2 : q11EdgeS001G023082F02LogP3 = N3.frac (423099811425402174692166499173405339655754408660520574172298393553369) (50889068369400782421551303088484441285521060004379452921587369244073265625) := rfl
  have hBridge3 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt4 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge8 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge10 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge9.trans hBridge8
  have hInt11 : (50889068369400782421551303088484441285521060004379452921587369244073265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423099811425402174692166499173405339655754408660520574172298393553369 : Int) * (75072511290046195866889 : Int) * (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 : Int) = (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041 : Int) * 50889068369400782421551303088484441285521060004379452921587369244073265625 * 3705739045134706070953225 := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogP3 * (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041) (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041 : Int) * 188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 = (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041 : Int) * 188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 := rfl
  have hBridge19 : (q11EdgeS001G023082F02LogP3 * (q11EdgeS001G023082F02LogY ^ 2)) = q11EdgeS001G023082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 3 q11EdgeS001G023082F02LogP3 q11EdgeS001G023082F02LogP4 q11EdgeS001G023082F02LogP3_exact hBridge19
theorem q11EdgeS001G023082F02LogP5_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F02LogP5 := by
  have hBridge1 : q11EdgeS001G023082F02LogP5 = N3.frac (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449) (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625) := rfl
  have hBridge2 : q11EdgeS001G023082F02LogP4 = N3.frac (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041) (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625) := rfl
  have hBridge3 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt4 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge8 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge10 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge9.trans hBridge8
  have hInt11 : (188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31763165370049921214937590663970618477199747319233783645572509872518066817975789970041499041 : Int) * (75072511290046195866889 : Int) * (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 : Int) = (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449 : Int) * 188581607627018029127604333176980204112977227456255681127080588901086091950906928577091582375390625 * 3705739045134706070953225 := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogP4 * (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449) (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449 : Int) * 698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 = (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449 : Int) * 698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 := rfl
  have hBridge19 : (q11EdgeS001G023082F02LogP4 * (q11EdgeS001G023082F02LogY ^ 2)) = q11EdgeS001G023082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 4 q11EdgeS001G023082F02LogP4 q11EdgeS001G023082F02LogP5 q11EdgeS001G023082F02LogP4_exact hBridge19
theorem q11EdgeS001G023082F02LogP6_exact : (q11EdgeS001G023082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F02LogP6 := by
  have hBridge1 : q11EdgeS001G023082F02LogP6 = N3.frac (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161) (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625) := rfl
  have hBridge2 : q11EdgeS001G023082F02LogP5 = N3.frac (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449) (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625) := rfl
  have hBridge3 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hInt4 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge8 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge10 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge9.trans hBridge8
  have hInt11 : (698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2384540590850677065231420912354063045954615794027705180290283364377011724741730350446580015909877331277504057153449 : Int) * (75072511290046195866889 : Int) * (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 : Int) = (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161 : Int) * 698834226577713594874588992218313806625931561236976660431413162514139892195448348922757664633612842274221384418375478515625 * 3705739045134706070953225 := rfl
  have hBridge15 : (q11EdgeS001G023082F02LogP5 * (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161) (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161 : Int) * 2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 = (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161 : Int) * 2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 := rfl
  have hBridge19 : (q11EdgeS001G023082F02LogP5 * (q11EdgeS001G023082F02LogY ^ 2)) = q11EdgeS001G023082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02LogY ^ 2) 5 q11EdgeS001G023082F02LogP5 q11EdgeS001G023082F02LogP6 q11EdgeS001G023082F02LogP5_exact hBridge19
def q11EdgeS001G023082F02LogPositive : QI := ⟨((1747742769741 : Rat) / 549755813888), ((436935692441 : Rat) / 137438953472)⟩
theorem q11EdgeS001G023082F02LogPositive_exact : logPos q11EdgeS001G023082F02LogArgument q11EdgeS001G023082F02LogK = q11EdgeS001G023082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082F02LogArgument q11EdgeS001G023082F02LogK q11EdgeS001G023082F02LogDown q11EdgeS001G023082F02LogUp q11EdgeS001G023082F02LogY q11EdgeS001G023082F02LogH0 q11EdgeS001G023082F02LogP6 q11EdgeS001G023082F02LogPositive
    q11EdgeS001G023082F02LogDown_exact q11EdgeS001G023082F02LogUp_exact q11EdgeS001G023082F02LogY_exact q11EdgeS001G023082F02LogH0_exact q11EdgeS001G023082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02LogDown = N3.frac (825517994109) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082F02LogUp = N3.frac (412758997055) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082F02LogY = N3.frac (-273993633667) (1925029621885) := rfl
  have hBridge7 : q11EdgeS001G023082F02LogH0 = N3.frac (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612) (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125) := rfl
  have hBridge8 : q11EdgeS001G023082F02LogP6 = N3.frac (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161) (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825517994109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825517994108 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925029621885 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925029621884 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273993633667 : Int) * 1 < (0 : Int) * 1925029621885 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273993633666 rfl
  have hBridge16 : q11EdgeS001G023082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082F02LogY) = N3.frac (273993633667) (1925029621885) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273993633667) (1925029621885))
  have hInt18 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273993633667 : Int) * (487602789700830522064632858695494222989953169863521584604957598870113411508485505936760571351684993318455878071824947265083612 : Int) * (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) = (-133600060136296598588229375982264219637424038245071157438798099256885787187599599575615929655623193082478342526514422915100912726453165204 : Int) * 1925029621885 * 484292119018355521248090171607291467991770571937224825678969321622298945291445705803471061591093699696035419401934206611328125 := rfl
  have hBridge22 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0) = N3.frac (-133600060136296598588229375982264219637424038245071157438798099256885787187599599575615929655623193082478342526514422915100912726453165204) (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-133600060136296598588229375982264219637424038245071157438798099256885787187599599575615929655623193082478342526514422915100912726453165204 : Int) * (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) = (-267200120272593197176458751964528439274848076490142314877596198513771574375199199151231859311246386164956685053028845830201825452906330408 : Int) * 1 * 932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) = N3.frac (-267200120272593197176458751964528439274848076490142314877596198513771574375199199151231859311246386164956685053028845830201825452906330408) (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4985243974763176702084457394601203219894636618267180145955371803332307838214663371975422669718996657957778759314523281947332565994054265378214411491475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273993633667 : Int) * (179013450428210880603456268194423454385247122256866445041289824259179222198816775586084296069455407106965753649089119448683628178251250161 : Int) * (4985243974763176702084457394601203219894636618267180145955371803332307838214663371975422669718996657957778759314523281947332565994054265378214411491475830078125 : Int) = (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * 1925029621885 * 2589697279505547208263995910371275704757614022998294287338595377924135811909048634029260284615174399996076431967794452787713480735540242851806640625 := rfl
  have hBridge32 : ((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) = N3.frac (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387) (4985243974763176702084457394601203219894636618267180145955371803332307838214663371975422669718996657957778759314523281947332565994054265378214411491475830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925029621885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273993633667 : Int) * (-273993633667 : Int) * (3705739045134706070953225 : Int) = (75072511290046195866889 : Int) * 1925029621885 * 1925029621885 := rfl
  have hBridge37 : (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) = N3.frac (75072511290046195866889) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082F02LogY ^ 2) = (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogY) := pow_two q11EdgeS001G023082F02LogY
  have hBridge39 : (q11EdgeS001G023082F02LogY ^ 2) = N3.frac (75072511290046195866889) (3705739045134706070953225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3705739045134706070953225 - (75072511290046195866889 : Int) * 1) * (3705739045134706070953225 : Int) = (3630666533844659875086336 : Int) * 1 * 3705739045134706070953225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2)) = N3.frac (3630666533844659875086336) (3705739045134706070953225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4985243974763176702084457394601203219894636618267180145955371803332307838214663371975422669718996657957778759314523281947332565994054265378214411491475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3705739045134706070953225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4884250683001198641326355909679942531201239246493246701676981774151999308536920228669460341655153906264160635244667805494663295669061363902724020633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3630666533844659875086336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * 3705739045134706070953225 * (4884250683001198641326355909679942531201239246493246701676981774151999308536920228669460341655153906264160635244667805494663295669061363902724020633600000000000 : Int) = (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * 4985243974763176702084457394601203219894636618267180145955371803332307838214663371975422669718996657957778759314523281947332565994054265378214411491475830078125 * (3630666533844659875086336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))) = N3.frac (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387) (4884250683001198641326355909679942531201239246493246701676981774151999308536920228669460341655153906264160635244667805494663295669061363902724020633600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4884250683001198641326355909679942531201239246493246701676981774151999308536920228669460341655153906264160635244667805494663295669061363902724020633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * (2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 : Int) = (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * 1 * 4884250683001198641326355909679942531201239246493246701676981774151999308536920228669460341655153906264160635244667805494663295669061363902724020633600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2)))) = N3.frac (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387) (2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G023082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G023082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G023082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412758997055 : Int) * 1099511627776 - (825517994109 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G023082F02LogUp - q11EdgeS001G023082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825517994109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825517994109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825517994109 : Int) = (1 : Int) * 1099511627776 * (825517994109 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082F02LogUp - q11EdgeS001G023082F02LogDown) / q11EdgeS001G023082F02LogDown) = N3.frac (1) (825517994109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112826190777327688614638821513606672470748626593993998808738278982911184027202857282264533892234055234702110674151826306926722129955317506152924876636160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-267200120272593197176458751964528439274848076490142314877596198513771574375199199151231859311246386164956685053028845830201825452906330408 : Int) * 2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 - (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * 932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625) * (112826190777327688614638821513606672470748626593993998808738278982911184027202857282264533892234055234702110674151826306926722129955317506152924876636160000000000 : Int) = (-32337151152698448758175271273476787391059195297835795423321146787582659743404214391611364241544509492154838970649393582522156946287084253249219499715428763262049 : Int) * 932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 * 2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) = N3.frac (-32337151152698448758175271273476787391059195297835795423321146787582659743404214391611364241544509492154838970649393582522156946287084253249219499715428763262049) (112826190777327688614638821513606672470748626593993998808738278982911184027202857282264533892234055234702110674151826306926722129955317506152924876636160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112826190777327688614638821513606672470748626593993998808738278982911184027202857282264533892234055234702110674151826306926722129955317506152924876636160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32337151152698448758175271273476787391059195297835795423321146787582659743404214391611364241544509492154838970649393582522156946287084253249219499715428763262049 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 112826190777327688614638821513606672470748626593993998808738278982911184027202857282264533892234055234702110674151826306926722129955317506152924876636160000000000) * (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 : Int) = (3502818642582202238900008591099111433701559006113374107731339481169028734311236910662294184524007008017544909740542016467410320665645939362700203731269177673045965104039 : Int) * 112826190777327688614638821513606672470748626593993998808738278982911184027202857282264533892234055234702110674151826306926722129955317506152924876636160000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogK : Rat) * L2.lo)) = N3.frac (3502818642582202238900008591099111433701559006113374107731339481169028734311236910662294184524007008017544909740542016467410320665645939362700203731269177673045965104039) (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-267200120272593197176458751964528439274848076490142314877596198513771574375199199151231859311246386164956685053028845830201825452906330408 : Int) * 2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 + (49048545758092876302286872641717763493104084704913827017987752797244361469240597850787729840235932803058322989243092662458227024452211613297808770387 : Int) * 932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625) * (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 : Int) = (-161685755740831815650637447515727401794822369755364889982935545855602956924694176959267665000658616274585193898234022691580475921379720380949175733233556164391451 : Int) * 932276674755790346442713106327569057337184684387986098133021351599089093438826028167862847815242651209464802844872798590652447626416015625 * 2442125341500599320663177954839971265600619623246623350838490887075999654268460114334730170827576953132080317622333902747331647834530681951362010316800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) = N3.frac (-161685755740831815650637447515727401794822369755364889982935545855602956924694176959267665000658616274585193898234022691580475921379720380949175733233556164391451) (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825517994109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-161685755740831815650637447515727401794822369755364889982935545855602956924694176959267665000658616274585193898234022691580475921379720380949175733233556164391451 : Int) * 825517994109 + (1 : Int) * 564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000) * (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 : Int) = (-161685755740148449621171890468328325489041039875566318110652498249538492137445058246143817155519067136736892289743529051237979250450338466690776225982356164391451 : Int) * 564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 * 825517994109 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogUp - q11EdgeS001G023082F02LogDown) / q11EdgeS001G023082F02LogDown)) = N3.frac (-161685755740148449621171890468328325489041039875566318110652498249538492137445058246143817155519067136736892289743529051237979250450338466690776225982356164391451) (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-161685755740148449621171890468328325489041039875566318110652498249538492137445058246143817155519067136736892289743529051237979250450338466690776225982356164391451 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000) * (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 : Int) = (3502818642627795586893221717404753628392224840393555408156577667405795641635054236221836730721045195041165839253841411471786020368456248849474596945807596793304982920281 : Int) * 564130953886638443073194107568033362353743132969969994043691394914555920136014286411322669461170276173510553370759131534633610649776587530764624383180800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogUp - q11EdgeS001G023082F02LogDown) / q11EdgeS001G023082F02LogDown)) + ((q11EdgeS001G023082F02LogK : Rat) * L2.hi)) = N3.frac (3502818642627795586893221717404753628392224840393555408156577667405795641635054236221836730721045195041165839253841411471786020368456248849474596945807596793304982920281) (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495485539482 : Int) * 1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 ≤ (3502818642582202238900008591099111433701559006113374107731339481169028734311236910662294184524007008017544909740542016467410320665645939362700203731269177673045965104039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43816624341692634630435258507598442057556771967631632866403779986983565621235039571115124803717556068193205555740240261780608222215457778371602878925011610814082187264 rfl
  have hInt115 : (3502818642582202238900008591099111433701559006113374107731339481169028734311236910662294184524007008017544909740542016467410320665645939362700203731269177673045965104039 : Int) * 1099511627776 < ((3495485539482 : Int)+1) * 1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058001644968148074496896982836216718789597784614341011750180975705508465894417863575999463987630639583194593996523688516800662578129439742653054119474988389185917812735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogK : Rat) * L2.lo))) = N3.frac (3495485539482) 1099511627776 := root129_rdn_cert (3495485539482 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495485539528 : Int)-1) * 1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 < (3502818642627795586893221717404753628392224840393555408156577667405795641635054236221836730721045195041165839253841411471786020368456248849474596945807596793304982920281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592410773174248228707019175399012446606804612728981766821511784924565707460409376984094073566417522505719467400991668121546247764343296324088433356639589490040353325055 rfl
  have hInt119 : (3502818642627795586893221717404753628392224840393555408156577667405795641635054236221836730721045195041165839253841411471786020368456248849474596945807596793304982920281 : Int) * 1099511627776 ≤ (3495485539528 : Int) * 1101818269309840709127332241343815160847154556581972644616584755692492031515652903147114588791348195651387799552263928778581270800344897521024656998400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 509407496135592480420313065944802714240349943852990877795072970767926324055243526163020515224930673145668332151272260657035023036001601196936223641760410509959646674944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogUp - q11EdgeS001G023082F02LogDown) / q11EdgeS001G023082F02LogDown)) + ((q11EdgeS001G023082F02LogK : Rat) * L2.hi))) = N3.frac (3495485539528) 1099511627776 := root129_rup_cert (3495485539528 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082F02LogPositive.lo = N3.frac (1747742769741) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G023082F02LogPositive.hi = N3.frac (436935692441) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495485539482 : Int) * 549755813888 = (1747742769741 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogK : Rat) * L2.lo))) = q11EdgeS001G023082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495485539528 : Int) * 137438953472 = (436935692441 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082F02LogY * q11EdgeS001G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F02LogY) * q11EdgeS001G023082F02LogP6) / ((1 : Rat) - (q11EdgeS001G023082F02LogY ^ 2))))) + ((q11EdgeS001G023082F02LogUp - q11EdgeS001G023082F02LogDown) / q11EdgeS001G023082F02LogDown)) + ((q11EdgeS001G023082F02LogK : Rat) * L2.hi))) = q11EdgeS001G023082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082F02LogValue : QI := ⟨((1747742769741 : Rat) / 549755813888), ((436935692441 : Rat) / 137438953472)⟩
theorem q11EdgeS001G023082F02LogValue_exact : logI q11EdgeS001G023082F02LogArgument = q11EdgeS001G023082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082F02LogArgument q11EdgeS001G023082F02LogK q11EdgeS001G023082F02LogPositive q11EdgeS001G023082F02LogValue q11EdgeS001G023082F02LogK_exact q11EdgeS001G023082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02LogArgument = N3.frac (2357425121518010895276127549694456614455161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (2357425121518010895276127549694456614455161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2357425121518010895276127549694456614455160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F02LogPositive.lo = N3.frac (1747742769741) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G023082F02LogPositive.hi = N3.frac (436935692441) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G023082F02LogValue.lo = N3.frac (1747742769741) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G023082F02LogValue.hi = N3.frac (436935692441) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747742769741 : Int) * 549755813888 = (1747742769741 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G023082F02LogPositive.lo = q11EdgeS001G023082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436935692441 : Int) * 137438953472 = (436935692441 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G023082F02LogPositive.hi = q11EdgeS001G023082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082F02AtanMagnitude : Rat := ((1534994598044668650869 : Rat) / 34881305762500000000)
def q11EdgeS001G023082F02AtanReduced : Rat := ((34881305762500000000 : Rat) / 1534994598044668650869)
def q11EdgeS001G023082F02AtanRatio : Rat := ((34881305762500000000 : Rat) / 1534994598044668650869)
def q11EdgeS001G023082F02AtanDown : Rat := ((24985365633 : Rat) / 1099511627776)
def q11EdgeS001G023082F02AtanUp : Rat := ((12492682817 : Rat) / 549755813888)
def q11EdgeS001G023082F02AtanIndex : Nat := 0
theorem q11EdgeS001G023082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082F02AtanArgument = q11EdgeS001G023082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082F02AtanArgument = N3.frac (1534994598044668650869) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (1534994598044668650869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534994598044668650869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082F02AtanMagnitude = N3.frac (1534994598044668650869) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534994598044668650869 : Int) * 34881305762500000000 = (1534994598044668650869 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082F02AtanArgument = q11EdgeS001G023082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082F02AtanMagnitude = q11EdgeS001G023082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G023082F02AtanMagnitude = N3.frac (1534994598044668650869) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (1534994598044668650869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500113292282168650868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (1534994598044668650869 : Int) = (34881305762500000000 : Int) * 1 * (1534994598044668650869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082F02AtanMagnitude) = N3.frac (34881305762500000000) (1534994598044668650869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082F02AtanReduced = N3.frac (34881305762500000000) (1534994598044668650869) := rfl
  have hInt14 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 1534994598044668650869 = (34881305762500000000 : Int) * 1534994598044668650869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082F02AtanMagnitude) = q11EdgeS001G023082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082F02AtanIndex_exact : atIdx q11EdgeS001G023082F02AtanReduced = q11EdgeS001G023082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G023082F02AtanReduced = N3.frac (34881305762500000000) (1534994598044668650869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1534994598044668650869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534994598044668650868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 1534994598044668650869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255944151944668650868 rfl
  have hBridge13 : q11EdgeS001G023082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082F02AtanIndex]
theorem q11EdgeS001G023082F02AtanRatio_exact : (q11EdgeS001G023082F02AtanReduced - (q11EdgeS001G023082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082F02AtanReduced * ((q11EdgeS001G023082F02AtanIndex : Rat) / 4)) = q11EdgeS001G023082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G023082F02AtanReduced = N3.frac (34881305762500000000) (1534994598044668650869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 1534994598044668650869) * (1534994598044668650869 : Int) = (34881305762500000000 : Int) * 1534994598044668650869 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082F02AtanReduced - ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (1534994598044668650869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1534994598044668650869 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082F02AtanReduced * ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082F02AtanReduced * ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (1534994598044668650869 : Int) = (34881305762500000000 : Int) * 1534994598044668650869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F02AtanReduced - ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F02AtanReduced * ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (1534994598044668650869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082F02AtanRatio = N3.frac (34881305762500000000) (1534994598044668650869) := rfl
  have hInt35 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1534994598044668650869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 1534994598044668650869 = (34881305762500000000 : Int) * 1534994598044668650869 := rfl
  have hBridge38 : ((q11EdgeS001G023082F02AtanReduced - ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F02AtanReduced * ((q11EdgeS001G023082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082F02AtanDown_exact : rdn q11EdgeS001G023082F02AtanRatio = q11EdgeS001G023082F02AtanDown := by
  have hBridge1 : q11EdgeS001G023082F02AtanRatio = N3.frac (34881305762500000000) (1534994598044668650869) := rfl
  have hInt2 : 0 < (1534994598044668650869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24985365633 : Int) * 1534994598044668650869 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1052830750905211814923 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((24985365633 : Int)+1) * 1534994598044668650869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482163847139456835945 rfl
  have hBridge5 : (rdn q11EdgeS001G023082F02AtanRatio) = N3.frac (24985365633) 1099511627776 := root129_rdn_cert (24985365633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24985365633 : Int) * 1099511627776 = (24985365633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082F02AtanRatio) = q11EdgeS001G023082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082F02AtanUp_exact : rup q11EdgeS001G023082F02AtanRatio = q11EdgeS001G023082F02AtanUp := by
  have hBridge1 : q11EdgeS001G023082F02AtanRatio = N3.frac (34881305762500000000) (1534994598044668650869) := rfl
  have hInt2 : 0 < (1534994598044668650869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24985365634 : Int)-1) * 1534994598044668650869 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052830750905211814922 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (24985365634 : Int) * 1534994598044668650869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482163847139456835946 rfl
  have hBridge5 : (rup q11EdgeS001G023082F02AtanRatio) = N3.frac (24985365634) 1099511627776 := root129_rup_cert (24985365634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F02AtanUp = N3.frac (12492682817) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24985365634 : Int) * 549755813888 = (12492682817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082F02AtanRatio) = q11EdgeS001G023082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082F02AtanH0 : Rat := ((993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G023082F02AtanH1 : Rat := ((822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G023082F02AtanH2 : Rat := ((135997063814813190690580989497299653128688205343096111024235339348050689757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G023082F02AtanH3 : Rat := ((16070063909581560293597154579834367672181566365191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G023082F02AtanH4 : Rat := ((13292565599298588644351735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G023082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F02AtanP1 : Rat := ((624268495814697490689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G023082F02AtanP2 : Rat := ((389711154866744978449129087444953241694721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G023082F02AtanP3 : Rat := ((243284396450871513208694653595781205916978588540520328477952769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G023082F02AtanP4 : Rat := ((151874784227572088301477311593060524828770357792643727320340138194094802564159267841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G023082F02AtanP5 : Rat := ((94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G023082F02AtanP6 : Rat := ((59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G023082F02AtanH6_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 6 0 = q11EdgeS001G023082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082F02AtanH5_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 5 1 = q11EdgeS001G023082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-624268495814697490689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH6)) = q11EdgeS001G023082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F02AtanDown ^ 2) 5 0 q11EdgeS001G023082F02AtanH6 q11EdgeS001G023082F02AtanH5 q11EdgeS001G023082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d1df5ededd58236 : q11EdgeS001G023082F02AtanH4 = N3.frac (13292565599298588644351735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanH4_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 4 2 = q11EdgeS001G023082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH4 = N3.frac (13292565599298588644351735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d1df5ededd58236
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-624268495814697490689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-624268495814697490689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH5) = N3.frac (-624268495814697490689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-624268495814697490689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292565599298588644351735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH5)) = N3.frac (13292565599298588644351735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292565599298588644351735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292565599298588644351735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH5)) = q11EdgeS001G023082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F02AtanDown ^ 2) 4 1 q11EdgeS001G023082F02AtanH5 q11EdgeS001G023082F02AtanH4 q11EdgeS001G023082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fab21f6fa3273afa : q11EdgeS001G023082F02AtanH3 = N3.frac (16070063909581560293597154579834367672181566365191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanH3_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 3 3 = q11EdgeS001G023082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH3 = N3.frac (16070063909581560293597154579834367672181566365191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fab21f6fa3273afa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F02AtanH4 = N3.frac (13292565599298588644351735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d1df5ededd58236
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-624268495814697490689 : Int) * (13292565599298588644351735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-922014436910258091911225720677934861955943935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH4) = N3.frac (-922014436910258091911225720677934861955943935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-922014436910258091911225720677934861955943935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070063909581560293597154579834367672181566365191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH4)) = N3.frac (16070063909581560293597154579834367672181566365191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070063909581560293597154579834367672181566365191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070063909581560293597154579834367672181566365191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH4)) = q11EdgeS001G023082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F02AtanDown ^ 2) 3 2 q11EdgeS001G023082F02AtanH4 q11EdgeS001G023082F02AtanH3 q11EdgeS001G023082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9567995e241eb90f : q11EdgeS001G023082F02AtanH2 = N3.frac (135997063814813190690580989497299653128688205343096111024235339348050689757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanH2_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 2 4 = q11EdgeS001G023082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH2 = N3.frac (135997063814813190690580989497299653128688205343096111024235339348050689757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9567995e241eb90f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F02AtanH3 = N3.frac (16070063909581560293597154579834367672181566365191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fab21f6fa3273afa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624268495814697490689 : Int) * (16070063909581560293597154579834367672181566365191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10032034624480537466583611981014518005610943265309750225667630296206599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH3) = N3.frac (-10032034624480537466583611981014518005610943265309750225667630296206599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10032034624480537466583611981014518005610943265309750225667630296206599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135997063814813190690580989497299653128688205343096111024235339348050689757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH3)) = N3.frac (135997063814813190690580989497299653128688205343096111024235339348050689757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135997063814813190690580989497299653128688205343096111024235339348050689757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135997063814813190690580989497299653128688205343096111024235339348050689757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH3)) = q11EdgeS001G023082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F02AtanDown ^ 2) 2 3 q11EdgeS001G023082F02AtanH3 q11EdgeS001G023082F02AtanH2 q11EdgeS001G023082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3bb4f621e70ce8e3 : q11EdgeS001G023082F02AtanH1 = N3.frac (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanH1_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 1 5 = q11EdgeS001G023082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH1 = N3.frac (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bb4f621e70ce8e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F02AtanH2 = N3.frac (135997063814813190690580989497299653128688205343096111024235339348050689757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9567995e241eb90f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-624268495814697490689 : Int) * (135997063814813190690580989497299653128688205343096111024235339348050689757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-84898682462888855889557113232004048193644918219237956760743467782220965910167587863603535172573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH2) = N3.frac (-84898682462888855889557113232004048193644918219237956760743467782220965910167587863603535172573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-84898682462888855889557113232004048193644918219237956760743467782220965910167587863603535172573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH2)) = N3.frac (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH2)) = q11EdgeS001G023082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F02AtanDown ^ 2) 1 4 q11EdgeS001G023082F02AtanH2 q11EdgeS001G023082F02AtanH1 q11EdgeS001G023082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dac3c50c8bcb35e3 : q11EdgeS001G023082F02AtanH0 = N3.frac (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanH0_exact : hsum (-q11EdgeS001G023082F02AtanDown ^ 2) 0 6 = q11EdgeS001G023082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge8 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (-624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F02AtanH0 = N3.frac (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dac3c50c8bcb35e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F02AtanH1 = N3.frac (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bb4f621e70ce8e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-624268495814697490689 : Int) * (822100312782161715154414685535581551977460306352653602559328788608207931527816108995249592865064041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-171070441889770806228111443320833930956367577929789047066216142332046727463052647854693113163299277094034949125328738083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH1) = N3.frac (-171070441889770806228111443320833930956367577929789047066216142332046727463052647854693113163299277094034949125328738083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-171070441889770806228111443320833930956367577929789047066216142332046727463052647854693113163299277094034949125328738083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH1)) = N3.frac (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F02AtanDown ^ 2)) * q11EdgeS001G023082F02AtanH1)) = q11EdgeS001G023082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F02AtanDown ^ 2) 0 5 q11EdgeS001G023082F02AtanH1 q11EdgeS001G023082F02AtanH0 q11EdgeS001G023082F02AtanH1_exact hBridge33
theorem q11EdgeS001G023082F02AtanP0_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2cc6c9a08dc93099 : q11EdgeS001G023082F02AtanP1 = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanP1_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP1 = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cc6c9a08dc93099
  have hBridge2 : q11EdgeS001G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge10 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (624268495814697490689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02AtanP0 * (q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624268495814697490689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (624268495814697490689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F02AtanP0 * (q11EdgeS001G023082F02AtanDown ^ 2)) = q11EdgeS001G023082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02AtanDown ^ 2) 0 q11EdgeS001G023082F02AtanP0 q11EdgeS001G023082F02AtanP1 q11EdgeS001G023082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba003ca50fcc5527 : q11EdgeS001G023082F02AtanP2 = N3.frac (389711154866744978449129087444953241694721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanP2_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP2 = N3.frac (389711154866744978449129087444953241694721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba003ca50fcc5527
  have hBridge2 : q11EdgeS001G023082F02AtanP1 = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cc6c9a08dc93099
  have hBridge3 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge10 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624268495814697490689 : Int) * (624268495814697490689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (389711154866744978449129087444953241694721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02AtanP1 * (q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (389711154866744978449129087444953241694721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389711154866744978449129087444953241694721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (389711154866744978449129087444953241694721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F02AtanP1 * (q11EdgeS001G023082F02AtanDown ^ 2)) = q11EdgeS001G023082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02AtanDown ^ 2) 1 q11EdgeS001G023082F02AtanP1 q11EdgeS001G023082F02AtanP2 q11EdgeS001G023082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a433f76bf9d3f873 : q11EdgeS001G023082F02AtanP3 = N3.frac (243284396450871513208694653595781205916978588540520328477952769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanP3_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP3 = N3.frac (243284396450871513208694653595781205916978588540520328477952769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a433f76bf9d3f873
  have hBridge2 : q11EdgeS001G023082F02AtanP2 = N3.frac (389711154866744978449129087444953241694721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba003ca50fcc5527
  have hBridge3 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge10 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389711154866744978449129087444953241694721 : Int) * (624268495814697490689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (243284396450871513208694653595781205916978588540520328477952769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02AtanP2 * (q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (243284396450871513208694653595781205916978588540520328477952769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243284396450871513208694653595781205916978588540520328477952769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (243284396450871513208694653595781205916978588540520328477952769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F02AtanP2 * (q11EdgeS001G023082F02AtanDown ^ 2)) = q11EdgeS001G023082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02AtanDown ^ 2) 2 q11EdgeS001G023082F02AtanP2 q11EdgeS001G023082F02AtanP3 q11EdgeS001G023082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d19b845be8bfc608 : q11EdgeS001G023082F02AtanP4 = N3.frac (151874784227572088301477311593060524828770357792643727320340138194094802564159267841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanP4_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP4 = N3.frac (151874784227572088301477311593060524828770357792643727320340138194094802564159267841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d19b845be8bfc608
  have hBridge2 : q11EdgeS001G023082F02AtanP3 = N3.frac (243284396450871513208694653595781205916978588540520328477952769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a433f76bf9d3f873
  have hBridge3 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge10 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243284396450871513208694653595781205916978588540520328477952769 : Int) * (624268495814697490689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (151874784227572088301477311593060524828770357792643727320340138194094802564159267841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02AtanP3 * (q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (151874784227572088301477311593060524828770357792643727320340138194094802564159267841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151874784227572088301477311593060524828770357792643727320340138194094802564159267841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (151874784227572088301477311593060524828770357792643727320340138194094802564159267841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F02AtanP3 * (q11EdgeS001G023082F02AtanDown ^ 2)) = q11EdgeS001G023082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02AtanDown ^ 2) 3 q11EdgeS001G023082F02AtanP3 q11EdgeS001G023082F02AtanP4 q11EdgeS001G023082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f18b65489729bb4 : q11EdgeS001G023082F02AtanP5 = N3.frac (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanP5_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP5 = N3.frac (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f18b65489729bb4
  have hBridge2 : q11EdgeS001G023082F02AtanP4 = N3.frac (151874784227572088301477311593060524828770357792643727320340138194094802564159267841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d19b845be8bfc608
  have hBridge3 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge10 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151874784227572088301477311593060524828770357792643727320340138194094802564159267841 : Int) * (624268495814697490689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02AtanP4 * (q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F02AtanP4 * (q11EdgeS001G023082F02AtanDown ^ 2)) = q11EdgeS001G023082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02AtanDown ^ 2) 4 q11EdgeS001G023082F02AtanP4 q11EdgeS001G023082F02AtanP5 q11EdgeS001G023082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4609cc698772a742 : q11EdgeS001G023082F02AtanP6 = N3.frac (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanP6_exact : (q11EdgeS001G023082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G023082F02AtanP6 = N3.frac (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4609cc698772a742
  have hBridge2 : q11EdgeS001G023082F02AtanP5 = N3.frac (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f18b65489729bb4
  have hBridge3 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24985365633 : Int) * (24985365633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624268495814697490689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F02AtanDown ^ 2) = (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanDown) := pow_two q11EdgeS001G023082F02AtanDown
  have hBridge10 : (q11EdgeS001G023082F02AtanDown ^ 2) = N3.frac (624268495814697490689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94810643101928170677106643050915044165298782643525813612550682589776644940746370762200407732006154632449 : Int) * (624268495814697490689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F02AtanP5 * (q11EdgeS001G023082F02AtanDown ^ 2)) = N3.frac (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F02AtanP5 * (q11EdgeS001G023082F02AtanDown ^ 2)) = q11EdgeS001G023082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F02AtanDown ^ 2) 5 q11EdgeS001G023082F02AtanP5 q11EdgeS001G023082F02AtanP6 q11EdgeS001G023082F02AtanP5_exact hBridge19
def q11EdgeS001G023082F02AtanSeries : QI := ⟨((390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Rat) / (5005 * 2 ^ 520)), ((390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G023082F02AtanShifted : QI := ⟨((390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Rat) / (5005 * 2 ^ 520)), ((390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G023082F02AtanPositive : QI := ⟨((507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G023082F02AtanValue : QI := ⟨((1702127759883 : Rat) / 1099511627776), ((1702127759885 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1d2cd7c0df79b836 : q11EdgeS001G023082F02AtanSeries.lo = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f2d162f8a234c36 : q11EdgeS001G023082F02AtanSeries.hi = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanSeries_exact : atser q11EdgeS001G023082F02AtanRatio = q11EdgeS001G023082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082F02AtanRatio q11EdgeS001G023082F02AtanDown q11EdgeS001G023082F02AtanUp q11EdgeS001G023082F02AtanH0 q11EdgeS001G023082F02AtanP6 q11EdgeS001G023082F02AtanSeries
    q11EdgeS001G023082F02AtanDown_exact q11EdgeS001G023082F02AtanUp_exact q11EdgeS001G023082F02AtanH0_exact q11EdgeS001G023082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02AtanDown = N3.frac (24985365633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082F02AtanUp = N3.frac (12492682817) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082F02AtanH0 = N3.frac (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dac3c50c8bcb35e3
  have hBridge7 : q11EdgeS001G023082F02AtanP6 = N3.frac (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4609cc698772a742
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24985365633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24985365633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24985365633 : Int) * (993995132621570036211300769777838737685980362661321263392737636125817287749020807284558767899689765825728686260382456211677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (24835331825972253177256399779433657041595395699151052712745047915443654525361656407729530691049732266423979384872399110867361889096541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanH0) = N3.frac (24835331825972253177256399779433657041595395699151052712745047915443654525361656407729530691049732266423979384872399110867361889096541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24985365633 : Int) * (59187297556464823732451722920055835146362508012994509907184434073284727706034253650634226773994153994534303165215313394767361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) = N3.frac (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) / (13 : Rat)) = N3.frac (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((24835331825972253177256399779433657041595395699151052712745047915443654525361656407729530691049732266423979384872399110867361889096541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanH0) - ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) / (13 : Rat))) = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((24835331825972253177256399779433657041595395699151052712745047915443654525361656407729530691049732266423979384872399110867361889096541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1478816270277441083858202064678401469907039332667560145252643978887202439050111167883361198292481993357947048143773812338944983559504513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (390312960480492284916007521918837966105112188770742867282105878787924871349813953958324400008485651561181072904099066049433194902456952785762158574933457421313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanH0) + ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) / (13 : Rat))) = N3.frac (390312960480492284916007521918837966105112188770742867282105878787924871349813953958324400008485651561181072904099066049433194902456952785762158574933457421313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12492682817 : Int) * 1099511627776 - (24985365633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G023082F02AtanUp - q11EdgeS001G023082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((390312960480492284916007521918837966105112188770742867282105878787924871349813953958324400008485651561181072904099066049433194902456952785762158574933457421313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanH0) + ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F02AtanUp - q11EdgeS001G023082F02AtanDown)) = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082F02AtanSeries.lo = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d2cd7c0df79b836
  have hBridge52 : q11EdgeS001G023082F02AtanSeries.hi = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f2d162f8a234c36
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanH0) - ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) / (13 : Rat))) = q11EdgeS001G023082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanH0) + ((q11EdgeS001G023082F02AtanDown * q11EdgeS001G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F02AtanUp - q11EdgeS001G023082F02AtanDown)) = q11EdgeS001G023082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7c8d78df7df0ad6 : q11EdgeS001G023082F02AtanShifted.lo = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f300c6fcd7922357 : q11EdgeS001G023082F02AtanShifted.hi = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanShifted_exact : atanS q11EdgeS001G023082F02AtanReduced = q11EdgeS001G023082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082F02AtanReduced q11EdgeS001G023082F02AtanRatio q11EdgeS001G023082F02AtanIndex q11EdgeS001G023082F02AtanSeries q11EdgeS001G023082F02AtanShifted
    q11EdgeS001G023082F02AtanIndex_exact q11EdgeS001G023082F02AtanRatio_exact q11EdgeS001G023082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02AtanSeries.lo = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d2cd7c0df79b836
  have hBridge5 : q11EdgeS001G023082F02AtanSeries.hi = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f2d162f8a234c36
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082F02AtanSeries.lo) = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082F02AtanSeries.hi) = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082F02AtanShifted.lo = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7c8d78df7df0ad6
  have hBridge17 : q11EdgeS001G023082F02AtanShifted.hi = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f300c6fcd7922357
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082F02AtanSeries.lo) = q11EdgeS001G023082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082F02AtanSeries.hi) = q11EdgeS001G023082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e11d7df515b57f53 : q11EdgeS001G023082F02AtanPositive.lo = N3.frac (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04fc60c243fbfa39 : q11EdgeS001G023082F02AtanPositive.hi = N3.frac (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F02AtanPositive_exact : atanP q11EdgeS001G023082F02AtanMagnitude = q11EdgeS001G023082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082F02AtanMagnitude q11EdgeS001G023082F02AtanReduced q11EdgeS001G023082F02AtanShifted q11EdgeS001G023082F02AtanPositive
    q11EdgeS001G023082F02AtanReduced_exact q11EdgeS001G023082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02AtanMagnitude = N3.frac (1534994598044668650869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (1534994598044668650869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1500113292282168650868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082F02AtanShifted.lo = N3.frac (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7c8d78df7df0ad6
  have hBridge24 : q11EdgeS001G023082F02AtanShifted.hi = N3.frac (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f300c6fcd7922357
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (390312960496116636410339063036902860240226986131014600986144059397974951932738939511117326937187783607013850219753999839695835050048669904036996442891439752193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F02AtanShifted.hi) = N3.frac (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (390312960480492284914868833390724336470541373180940498150277458501770850037969418094581254130417065961910884781413854914547575675386246950261170937592638946303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F02AtanShifted.lo) = N3.frac (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082F02AtanPositive.lo = N3.frac (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e11d7df515b57f53
  have hBridge46 : q11EdgeS001G023082F02AtanPositive.hi = N3.frac (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04fc60c243fbfa39
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F02AtanShifted.hi) = q11EdgeS001G023082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F02AtanShifted.lo) = q11EdgeS001G023082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082F02AtanValue_exact : atanI q11EdgeS001G023082F02AtanArgument = q11EdgeS001G023082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082F02AtanArgument q11EdgeS001G023082F02AtanMagnitude q11EdgeS001G023082F02AtanPositive q11EdgeS001G023082F02AtanValue
    q11EdgeS001G023082F02AtanMagnitude_exact q11EdgeS001G023082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02AtanArgument = N3.frac (1534994598044668650869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (1534994598044668650869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534994598044668650869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F02AtanPositive.lo = N3.frac (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e11d7df515b57f53
  have hBridge10 : q11EdgeS001G023082F02AtanPositive.hi = N3.frac (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04fc60c243fbfa39
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1702127759883 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 271566407267015778644034421713637362369072542572302428197147375378240447043115657756905027730740144317463051778445612486782061411268714300638207291084404728901416527748661248 rfl
  have hInt13 : (507252548383409480117671339145223309795740607680926231415562303066569195817881958739507802242107138617328668685483852099706316169841771417405148569904875180842614559450249923 : Int) * 1099511627776 < ((1702127759883 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56099992583388022544285866938805312767813326236608357230130090568182545976992265186910308511082861813340705302723150621240585968974413543999978320612132871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G023082F02AtanPositive.lo) = N3.frac (1702127759883) 1099511627776 := root129_rdn_cert (1702127759883 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1702127759885 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 271566409092260891220235799544971531404391859159251506964719576293556899074102083702601675273290770652116310000750406437341676661926976285503846351605129407319828135344603135 rfl
  have hInt17 : (507252548383707490973944341967499668930956302999121193639892259313693814554717776943426167375183499109983211473839042282283481381918880319191291193427543166979906134481388861 : Int) * 1099511627776 ≤ (1702127759885 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56099990758142909968084489107471143732494009649659278462557889652866093946005839241213660968532235478687447080418356670680970718316151559134339260091408192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G023082F02AtanPositive.hi) = N3.frac (1702127759885) 1099511627776 := root129_rup_cert (1702127759885 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082F02AtanValue.lo = N3.frac (1702127759883) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082F02AtanValue.hi = N3.frac (1702127759885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702127759883 : Int) * 1099511627776 = (1702127759883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082F02AtanPositive.lo) = q11EdgeS001G023082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702127759885 : Int) * 1099511627776 = (1702127759885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082F02AtanPositive.hi) = q11EdgeS001G023082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082F02 : EV := ⟨⟨((3366094715923 : Rat) / 1099511627776), ((841523679009 : Rat) / 274877906944)⟩, ⟨((1747742769741 : Rat) / 1099511627776), ((436935692441 : Rat) / 274877906944)⟩, ⟨((1702127759883 : Rat) / 1099511627776), ((1702127759885 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082F02AtU_exact : edge q11EdgeS001G023082F02U q11EdgeS001G023082Y = q11EdgeS001G023082F02 := by
  refine q11Edge082_exact q11EdgeS001G023082F02U q11EdgeS001G023082Y q11EdgeS001G023082F02LogArgument q11EdgeS001G023082F02AtanArgument q11EdgeS001G023082F02LogValue q11EdgeS001G023082F02AtanValue q11EdgeS001G023082F02
    q11EdgeS001G023082F02LogArgument_exact q11EdgeS001G023082F02AtanArgument_exact q11EdgeS001G023082F02LogValue_exact q11EdgeS001G023082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F02U = N3.frac (1534994598044668650869) (313242445333504405000) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (313242445333504405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313242445333504404999 rfl
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (1534994598044668650869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534994598044668650869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082F02LogValue.lo = N3.frac (1747742769741) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G023082F02LogValue.hi = N3.frac (436935692441) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747742769741 : Int) * (1099511627776 : Int) = (1747742769741 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) = N3.frac (1747742769741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436935692441 : Int) * (274877906944 : Int) = (436935692441 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) = N3.frac (436935692441) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082F02AtanValue.lo = N3.frac (1702127759883) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082F02AtanValue.hi = N3.frac (1702127759885) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747742769741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648231141965 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) - (1 : Rat)) = N3.frac (648231141965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68882742191435224706403270656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1534994598044668650869 : Int) * (648231141965 : Int) * (68882742191435224706403270656000 : Int) = (199006260240120343126569551923517 : Int) * 313242445333504405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) - (1 : Rat))) = N3.frac (199006260240120343126569551923517) (68882742191435224706403270656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1702127759883 : Int) * (2152585693482350772075102208 : Int) = (371077742745738151411171875 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.lo) = N3.frac (371077742745738151411171875) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68882742191435224706403270656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68882742191435224706403270656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((199006260240120343126569551923517 : Int) * 2152585693482350772075102208 + (371077742745738151411171875 : Int) * 68882742191435224706403270656000) * (68882742191435224706403270656000 : Int) = (210880748007983963971727051923517 : Int) * 68882742191435224706403270656000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.lo)) = N3.frac (210880748007983963971727051923517) (68882742191435224706403270656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436935692441 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162057785497 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) - (1 : Rat)) = N3.frac (162057785497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1534994598044668650869 : Int) * (162057785497 : Int) * (86103427739294030883004088320000 : Int) = (248757825308976647846968784646893 : Int) * 313242445333504405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) - (1 : Rat))) = N3.frac (248757825308976647846968784646893) (86103427739294030883004088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1702127759885 : Int) * (2152585693482350772075102208 : Int) = (371077742746174167733203125 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.hi) = N3.frac (371077742746174167733203125) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248757825308976647846968784646893 : Int) * 2152585693482350772075102208 + (371077742746174167733203125 : Int) * 86103427739294030883004088320000) * (86103427739294030883004088320000 : Int) = (263600935018823614556296909646893 : Int) * 86103427739294030883004088320000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.hi)) = N3.frac (263600935018823614556296909646893) (86103427739294030883004088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68882742191435224706403270656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3366094715923 : Int) * 68882742191435224706403270656000 ≤ (210880748007983963971727051923517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2518478902360484513446669320192 rfl
  have hInt80 : (210880748007983963971727051923517 : Int) * 1099511627776 < ((3366094715923 : Int)+1) * 68882742191435224706403270656000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66364263289074740192956601335807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.lo))) = N3.frac (3366094715923) 1099511627776 := root129_rdn_cert (3366094715923 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86103427739294030883004088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3366094716036 : Int)-1) * 86103427739294030883004088320000 < (263600935018823614556296909646893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83270744925856135359259599699967 rfl
  have hInt84 : (263600935018823614556296909646893 : Int) * 1099511627776 ≤ (3366094716036 : Int) * 86103427739294030883004088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2832682813437895523744488620032 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.hi))) = N3.frac (3366094716036) 1099511627776 := root129_rup_cert (3366094716036 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082F02.g.lo = N3.frac (3366094715923) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3366094715923 : Int) * 1099511627776 = (3366094715923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.lo))) = q11EdgeS001G023082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082F02.g.hi = N3.frac (841523679009) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3366094716036 : Int) * 274877906944 = (841523679009 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F02AtanValue.hi))) = q11EdgeS001G023082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082F02.l.lo = N3.frac (1747742769741) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747742769741 : Int) * 1099511627776 = (1747742769741 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.lo) = q11EdgeS001G023082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082F02.l.hi = N3.frac (436935692441) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436935692441 : Int) * 274877906944 = (436935692441 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F02LogValue.hi) = q11EdgeS001G023082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082F02.a.lo = N3.frac (1702127759883) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702127759883 : Int) * 1099511627776 = (1702127759883 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082F02AtanValue.lo = q11EdgeS001G023082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082F02.a.hi = N3.frac (1702127759885) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702127759885 : Int) * 1099511627776 = (1702127759885 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082F02AtanValue.hi = q11EdgeS001G023082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082F02_exact : edge (q11EdgeS001G023082X + frequencyEdge 2) q11EdgeS001G023082Y = q11EdgeS001G023082F02 := by
  rw [q11EdgeS001G023082F02U_exact]
  exact q11EdgeS001G023082F02AtU_exact

end Li2Lean.P0.Q11Data
end
