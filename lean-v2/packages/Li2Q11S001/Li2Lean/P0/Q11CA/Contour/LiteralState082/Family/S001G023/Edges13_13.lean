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
def q11EdgeS001G023082F04U : Rat := ((2161479488711677460869 : Rat) / 313242445333504405000)
def q11EdgeS001G023082F04LogArgument : Rat := ((4673210285612991627693423368452947026235161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082F04AtanArgument : Rat := ((2161479488711677460869 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082F04U_exact : q11EdgeS001G023082X + frequencyEdge 4 = q11EdgeS001G023082F04U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 2 + (9 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (2161479488711677460869 : Int) * 313242445333504405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G023082X + frequencyEdge 4) = N3.frac (2161479488711677460869) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082F04U = N3.frac (2161479488711677460869) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2161479488711677460869 : Int) * 313242445333504405000 = (2161479488711677460869 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X + frequencyEdge 4) = q11EdgeS001G023082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082F04LogArgument_exact : q11EdgeS001G023082F04U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082F04LogArgument := by
  have hBridge1 : q11EdgeS001G023082F04U = N3.frac (2161479488711677460869) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161479488711677460869 : Int) * (2161479488711677460869 : Int) * (98120829558513495592165638154404025000000 : Int) = (4671993580121294611987017118452947026235161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082F04U * q11EdgeS001G023082F04U) = N3.frac (4671993580121294611987017118452947026235161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04U ^ 2) = (q11EdgeS001G023082F04U * q11EdgeS001G023082F04U) := pow_two q11EdgeS001G023082F04U
  have hBridge8 : (q11EdgeS001G023082F04U ^ 2) = N3.frac (4671993580121294611987017118452947026235161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4671993580121294611987017118452947026235161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (4673210285612991627693423368452947026235161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082F04U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (4673210285612991627693423368452947026235161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082F04LogArgument = N3.frac (4673210285612991627693423368452947026235161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4673210285612991627693423368452947026235161 : Int) * 98120829558513495592165638154404025000000 = (4673210285612991627693423368452947026235161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082F04U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082F04AtanArgument_exact : q11EdgeS001G023082F04U / q11EdgeS001G023082Y = q11EdgeS001G023082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G023082F04U = N3.frac (2161479488711677460869) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2161479488711677460869 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (2161479488711677460869 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082F04U / q11EdgeS001G023082Y) = N3.frac (2161479488711677460869) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082F04AtanArgument = N3.frac (2161479488711677460869) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2161479488711677460869 : Int) * 34881305762500000000 = (2161479488711677460869 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082F04U / q11EdgeS001G023082Y) = q11EdgeS001G023082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082F04LogK : Int := 6
def q11EdgeS001G023082F04LogDown : Rat := ((409113649657 : Rat) / 549755813888)
def q11EdgeS001G023082F04LogUp : Rat := ((818227299315 : Rat) / 1099511627776)
def q11EdgeS001G023082F04LogY : Rat := ((-140642164231 : Rat) / 958869463545)
theorem q11EdgeS001G023082F04LogK_exact : logRed q11EdgeS001G023082F04LogArgument = q11EdgeS001G023082F04LogK := by
  have hBridge1 : q11EdgeS001G023082F04LogArgument = N3.frac (4673210285612991627693423368452947026235161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7279673008916741004749012142412960654441 : Int) * 4673210285612991627693423368452947026235161 + (-346709693897173925066264214808728142355797 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082F04LogArgument.num = (4673210285612991627693423368452947026235161 : Int) ∧ q11EdgeS001G023082F04LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (7279673008916741004749012142412960654441) (-346709693897173925066264214808728142355797) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4673210285612991627693423368452947026235161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4673210285612991627693423368452947026235161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4673210285612991627693423368452947026235161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3139866545872431858949300420940928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4673210285612991627693423368452947026235161 : Int) * 1 * (3139866545872431858949300420940928800000000 : Int) = (4673210285612991627693423368452947026235161 : Int) * 98120829558513495592165638154404025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082F04LogArgument / pow2z (5 : Int)) = N3.frac (4673210285612991627693423368452947026235161) (3139866545872431858949300420940928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3139866545872431858949300420940928800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139866545872431858949300420940928799999999 rfl
  have hInt41 : (4 : Int) * 3139866545872431858949300420940928800000000 < (4673210285612991627693423368452947026235161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1460164673349247447283068421595125878705482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G023082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4673210285612991627693423368452947026235161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G023082F04LogDown_exact : rdn (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK) = q11EdgeS001G023082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogArgument = N3.frac (4673210285612991627693423368452947026235161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279733091744863717898600841881857600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4673210285612991627693423368452947026235161 : Int) * 1 * (6279733091744863717898600841881857600000000 : Int) = (4673210285612991627693423368452947026235161 : Int) * 98120829558513495592165638154404025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK) = N3.frac (4673210285612991627693423368452947026235161) (6279733091744863717898600841881857600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6279733091744863717898600841881857600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818227299314 : Int) * 6279733091744863717898600841881857600000000 ≤ (4673210285612991627693423368452947026235161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2731070711098357985337706178594761675431936 rfl
  have hInt18 : (4673210285612991627693423368452947026235161 : Int) * 1099511627776 < ((818227299314 : Int)+1) * 6279733091744863717898600841881857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3548662380646505732560894663287095924568063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK)) = N3.frac (818227299314) 1099511627776 := root129_rdn_cert (818227299314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F04LogDown = N3.frac (409113649657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818227299314 : Int) * 549755813888 = (409113649657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK)) = q11EdgeS001G023082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F04LogUp_exact : rup (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK) = q11EdgeS001G023082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G023082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogArgument = N3.frac (4673210285612991627693423368452947026235161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6279733091744863717898600841881857600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4673210285612991627693423368452947026235161 : Int) * 1 * (6279733091744863717898600841881857600000000 : Int) = (4673210285612991627693423368452947026235161 : Int) * 98120829558513495592165638154404025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK) = N3.frac (4673210285612991627693423368452947026235161) (6279733091744863717898600841881857600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6279733091744863717898600841881857600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818227299315 : Int)-1) * 6279733091744863717898600841881857600000000 < (4673210285612991627693423368452947026235161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2731070711098357985337706178594761675431935 rfl
  have hInt18 : (4673210285612991627693423368452947026235161 : Int) * 1099511627776 ≤ (818227299315 : Int) * 6279733091744863717898600841881857600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3548662380646505732560894663287095924568064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK)) = N3.frac (818227299315) 1099511627776 := root129_rup_cert (818227299315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F04LogUp = N3.frac (818227299315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818227299315 : Int) * 1099511627776 = (818227299315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082F04LogArgument / pow2z q11EdgeS001G023082F04LogK)) = q11EdgeS001G023082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F04LogY_exact : logCoordinate q11EdgeS001G023082F04LogDown = q11EdgeS001G023082F04LogY := by
  have hBridge1 : q11EdgeS001G023082F04LogDown = N3.frac (409113649657) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409113649657 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140642164231 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082F04LogDown - (1 : Rat)) = N3.frac (-140642164231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409113649657 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958869463545 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082F04LogDown + (1 : Rat)) = N3.frac (958869463545) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140642164231 : Int) * 549755813888 * (958869463545 : Int) = (-140642164231 : Int) * 549755813888 * (958869463545 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082F04LogDown - (1 : Rat)) / (q11EdgeS001G023082F04LogDown + (1 : Rat))) = N3.frac (-140642164231) (958869463545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082F04LogDown = ((q11EdgeS001G023082F04LogDown - (1 : Rat)) / (q11EdgeS001G023082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082F04LogDown = N3.frac (-140642164231) (958869463545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt23 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140642164231 : Int) * 958869463545 = (-140642164231 : Int) * 958869463545 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082F04LogDown = q11EdgeS001G023082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082F04LogH0 : Rat := ((7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276 : Rat) / 7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875)
def q11EdgeS001G023082F04LogH1 : Rat := ((2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641 : Rat) / 7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875)
def q11EdgeS001G023082F04LogH2 : Rat := ((1736658713138554603219368023591130532758366741224010359372838739693965856 : Rat) / 8549675158258448456703457221622476242906313181831295118430684023244546875)
def q11EdgeS001G023082F04LogH3 : Rat := ((1351030661090887867967996536022718558032129503921 : Rat) / 9298879883707307367104262791910541870874160856875)
def q11EdgeS001G023082F04LogH4 : Rat := ((1143528788282894789558836 : Rat) / 10113737129309836923637275)
def q11EdgeS001G023082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F04LogP1 : Rat := ((19780218359579575821361 : Rat) / 919430648119076083967025)
def q11EdgeS001G023082F04LogP2 : Rat := ((391257038352648925485570621265904277783892321 : Rat) / 845352716700664306100387526537321988261287350625)
def q11EdgeS001G023082F04LogP3 : Rat := ((7739149653337796511537815771713249294731540247704324135799155668881 : Rat) / 777243196205313496063950656511134203900573925621026828948244002113140625)
def q11EdgeS001G023082F04LogP4 : Rat := ((153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041 : Rat) / 714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625)
def q11EdgeS001G023082F04LogP5 : Rat := ((3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801 : Rat) / 657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625)
def q11EdgeS001G023082F04LogP6 : Rat := ((59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161 : Rat) / 604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625)
theorem q11EdgeS001G023082F04LogH6_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 6 0 = q11EdgeS001G023082F04LogH6 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082F04LogH5_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 5 1 = q11EdgeS001G023082F04LogH5 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19780218359579575821361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919430648119076083967025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH6)) = q11EdgeS001G023082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 5 0 q11EdgeS001G023082F04LogH6 q11EdgeS001G023082F04LogH5 q11EdgeS001G023082F04LogH6_exact hBridge32
theorem q11EdgeS001G023082F04LogH4_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 4 2 = q11EdgeS001G023082F04LogH4 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH4 = N3.frac (1143528788282894789558836) (10113737129309836923637275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10113737129309836923637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19780218359579575821361 : Int) * (1 : Int) * (10113737129309836923637275 : Int) = (19780218359579575821361 : Int) * 919430648119076083967025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH5) = N3.frac (19780218359579575821361) (10113737129309836923637275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10113737129309836923637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10113737129309836923637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10113737129309836923637275 + (19780218359579575821361 : Int) * 9) * (10113737129309836923637275 : Int) = (1143528788282894789558836 : Int) * 9 * 10113737129309836923637275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH5)) = N3.frac (1143528788282894789558836) (10113737129309836923637275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10113737129309836923637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10113737129309836923637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1143528788282894789558836 : Int) * 10113737129309836923637275 = (1143528788282894789558836 : Int) * 10113737129309836923637275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH5)) = q11EdgeS001G023082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 4 1 q11EdgeS001G023082F04LogH5 q11EdgeS001G023082F04LogH4 q11EdgeS001G023082F04LogH5_exact hBridge32
theorem q11EdgeS001G023082F04LogH3_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 3 3 = q11EdgeS001G023082F04LogH3 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH3 = N3.frac (1351030661090887867967996536022718558032129503921) (9298879883707307367104262791910541870874160856875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F04LogH4 = N3.frac (1143528788282894789558836) (10113737129309836923637275) := rfl
  have hInt19 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10113737129309836923637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9298879883707307367104262791910541870874160856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19780218359579575821361 : Int) * (1143528788282894789558836 : Int) * (9298879883707307367104262791910541870874160856875 : Int) = (22619249132701101238816137178355433621535095796 : Int) * 919430648119076083967025 * 10113737129309836923637275 := rfl
  have hBridge23 : ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH4) = N3.frac (22619249132701101238816137178355433621535095796) (9298879883707307367104262791910541870874160856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9298879883707307367104262791910541870874160856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9298879883707307367104262791910541870874160856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9298879883707307367104262791910541870874160856875 + (22619249132701101238816137178355433621535095796 : Int) * 7) * (9298879883707307367104262791910541870874160856875 : Int) = (1351030661090887867967996536022718558032129503921 : Int) * 7 * 9298879883707307367104262791910541870874160856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH4)) = N3.frac (1351030661090887867967996536022718558032129503921) (9298879883707307367104262791910541870874160856875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9298879883707307367104262791910541870874160856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9298879883707307367104262791910541870874160856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1351030661090887867967996536022718558032129503921 : Int) * 9298879883707307367104262791910541870874160856875 = (1351030661090887867967996536022718558032129503921 : Int) * 9298879883707307367104262791910541870874160856875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH4)) = q11EdgeS001G023082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 3 2 q11EdgeS001G023082F04LogH4 q11EdgeS001G023082F04LogH3 q11EdgeS001G023082F04LogH4_exact hBridge32
theorem q11EdgeS001G023082F04LogH2_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 2 4 = q11EdgeS001G023082F04LogH2 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH2 = N3.frac (1736658713138554603219368023591130532758366741224010359372838739693965856) (8549675158258448456703457221622476242906313181831295118430684023244546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F04LogH3 = N3.frac (1351030661090887867967996536022718558032129503921) (9298879883707307367104262791910541870874160856875) := rfl
  have hInt19 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9298879883707307367104262791910541870874160856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19780218359579575821361 : Int) * (1351030661090887867967996536022718558032129503921 : Int) * (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) = (26723681486864911878676579266635284177104104857751335686701935045056481 : Int) * 919430648119076083967025 * 9298879883707307367104262791910541870874160856875 := rfl
  have hBridge23 : ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH3) = N3.frac (26723681486864911878676579266635284177104104857751335686701935045056481) (8549675158258448456703457221622476242906313181831295118430684023244546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8549675158258448456703457221622476242906313181831295118430684023244546875 + (26723681486864911878676579266635284177104104857751335686701935045056481 : Int) * 5) * (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) = (1736658713138554603219368023591130532758366741224010359372838739693965856 : Int) * 5 * 8549675158258448456703457221622476242906313181831295118430684023244546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH3)) = N3.frac (1736658713138554603219368023591130532758366741224010359372838739693965856) (8549675158258448456703457221622476242906313181831295118430684023244546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1736658713138554603219368023591130532758366741224010359372838739693965856 : Int) * 8549675158258448456703457221622476242906313181831295118430684023244546875 = (1736658713138554603219368023591130532758366741224010359372838739693965856 : Int) * 8549675158258448456703457221622476242906313181831295118430684023244546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH3)) = q11EdgeS001G023082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 2 3 q11EdgeS001G023082F04LogH3 q11EdgeS001G023082F04LogH2 q11EdgeS001G023082F04LogH3_exact hBridge32
theorem q11EdgeS001G023082F04LogH1_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 1 5 = q11EdgeS001G023082F04LogH1 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH1 = N3.frac (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641) (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F04LogH2 = N3.frac (1736658713138554603219368023591130532758366741224010359372838739693965856) (8549675158258448456703457221622476242906313181831295118430684023244546875) := rfl
  have hInt19 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8549675158258448456703457221622476242906313181831295118430684023244546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19780218359579575821361 : Int) * (1736658713138554603219368023591130532758366741224010359372838739693965856 : Int) * (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) = (34351488561947077673414718950972037950768665428972167763062583307368891263762680638766689450016 : Int) * 919430648119076083967025 * 8549675158258448456703457221622476242906313181831295118430684023244546875 := rfl
  have hBridge23 : ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH2) = N3.frac (34351488561947077673414718950972037950768665428972167763062583307368891263762680638766689450016) (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 + (34351488561947077673414718950972037950768665428972167763062583307368891263762680638766689450016 : Int) * 3) * (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) = (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641 : Int) * 3 * 7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH2)) = N3.frac (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641) (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641 : Int) * 7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 = (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641 : Int) * 7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH2)) = q11EdgeS001G023082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 1 4 q11EdgeS001G023082F04LogH2 q11EdgeS001G023082F04LogH1 q11EdgeS001G023082F04LogH2_exact hBridge32
theorem q11EdgeS001G023082F04LogH0_exact : hsum (q11EdgeS001G023082F04LogY ^ 2) 0 6 = q11EdgeS001G023082F04LogH0 := by
  have hBridge1 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt2 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge6 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge8 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F04LogH0 = N3.frac (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276) (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F04LogH1 = N3.frac (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641) (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875) := rfl
  have hInt19 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19780218359579575821361 : Int) * (2654629279216990295359091512588689318194930341284773799722454399559080863979328950826416211715641 : Int) * (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) = (52509146806645407529897880992246983517353907360358492194888584441676087233308826677623923268753779551294257703545607401 : Int) * 919430648119076083967025 * 7860833371965129653057030380913151840732485027567404895878175448755135918146698810562948566796875 := rfl
  have hBridge23 : ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH1) = N3.frac (52509146806645407529897880992246983517353907360358492194888584441676087233308826677623923268753779551294257703545607401) (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 + (52509146806645407529897880992246983517353907360358492194888584441676087233308826677623923268753779551294257703545607401 : Int) * 1) * (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) = (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276 : Int) * 1 * 7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH1)) = N3.frac (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276) (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276 : Int) * 7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 = (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276 : Int) * 7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F04LogY ^ 2) * q11EdgeS001G023082F04LogH1)) = q11EdgeS001G023082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 0 5 q11EdgeS001G023082F04LogH1 q11EdgeS001G023082F04LogH0 q11EdgeS001G023082F04LogH1_exact hBridge32
theorem q11EdgeS001G023082F04LogP0_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F04LogP0 := by
  have hBridge1 : q11EdgeS001G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082F04LogP1_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F04LogP1 := by
  have hBridge1 : q11EdgeS001G023082F04LogP1 = N3.frac (19780218359579575821361) (919430648119076083967025) := rfl
  have hBridge2 : q11EdgeS001G023082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt4 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge8 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge10 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19780218359579575821361 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 1 * 919430648119076083967025 := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogP0 * (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19780218359579575821361 : Int) * 919430648119076083967025 = (19780218359579575821361 : Int) * 919430648119076083967025 := rfl
  have hBridge19 : (q11EdgeS001G023082F04LogP0 * (q11EdgeS001G023082F04LogY ^ 2)) = q11EdgeS001G023082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 0 q11EdgeS001G023082F04LogP0 q11EdgeS001G023082F04LogP1 q11EdgeS001G023082F04LogP0_exact hBridge19
theorem q11EdgeS001G023082F04LogP2_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F04LogP2 := by
  have hBridge1 : q11EdgeS001G023082F04LogP2 = N3.frac (391257038352648925485570621265904277783892321) (845352716700664306100387526537321988261287350625) := rfl
  have hBridge2 : q11EdgeS001G023082F04LogP1 = N3.frac (19780218359579575821361) (919430648119076083967025) := rfl
  have hBridge3 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt4 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge8 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge10 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge9.trans hBridge8
  have hInt11 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845352716700664306100387526537321988261287350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19780218359579575821361 : Int) * (19780218359579575821361 : Int) * (845352716700664306100387526537321988261287350625 : Int) = (391257038352648925485570621265904277783892321 : Int) * 919430648119076083967025 * 919430648119076083967025 := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogP1 * (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (391257038352648925485570621265904277783892321) (845352716700664306100387526537321988261287350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845352716700664306100387526537321988261287350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845352716700664306100387526537321988261287350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391257038352648925485570621265904277783892321 : Int) * 845352716700664306100387526537321988261287350625 = (391257038352648925485570621265904277783892321 : Int) * 845352716700664306100387526537321988261287350625 := rfl
  have hBridge19 : (q11EdgeS001G023082F04LogP1 * (q11EdgeS001G023082F04LogY ^ 2)) = q11EdgeS001G023082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 1 q11EdgeS001G023082F04LogP1 q11EdgeS001G023082F04LogP2 q11EdgeS001G023082F04LogP1_exact hBridge19
theorem q11EdgeS001G023082F04LogP3_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F04LogP3 := by
  have hBridge1 : q11EdgeS001G023082F04LogP3 = N3.frac (7739149653337796511537815771713249294731540247704324135799155668881) (777243196205313496063950656511134203900573925621026828948244002113140625) := rfl
  have hBridge2 : q11EdgeS001G023082F04LogP2 = N3.frac (391257038352648925485570621265904277783892321) (845352716700664306100387526537321988261287350625) := rfl
  have hBridge3 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt4 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge8 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge10 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge9.trans hBridge8
  have hInt11 : (845352716700664306100387526537321988261287350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777243196205313496063950656511134203900573925621026828948244002113140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391257038352648925485570621265904277783892321 : Int) * (19780218359579575821361 : Int) * (777243196205313496063950656511134203900573925621026828948244002113140625 : Int) = (7739149653337796511537815771713249294731540247704324135799155668881 : Int) * 845352716700664306100387526537321988261287350625 * 919430648119076083967025 := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogP2 * (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (7739149653337796511537815771713249294731540247704324135799155668881) (777243196205313496063950656511134203900573925621026828948244002113140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777243196205313496063950656511134203900573925621026828948244002113140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777243196205313496063950656511134203900573925621026828948244002113140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7739149653337796511537815771713249294731540247704324135799155668881 : Int) * 777243196205313496063950656511134203900573925621026828948244002113140625 = (7739149653337796511537815771713249294731540247704324135799155668881 : Int) * 777243196205313496063950656511134203900573925621026828948244002113140625 := rfl
  have hBridge19 : (q11EdgeS001G023082F04LogP2 * (q11EdgeS001G023082F04LogY ^ 2)) = q11EdgeS001G023082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 2 q11EdgeS001G023082F04LogP2 q11EdgeS001G023082F04LogP3 q11EdgeS001G023082F04LogP2_exact hBridge19
theorem q11EdgeS001G023082F04LogP4_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F04LogP4 := by
  have hBridge1 : q11EdgeS001G023082F04LogP4 = N3.frac (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041) (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625) := rfl
  have hBridge2 : q11EdgeS001G023082F04LogP3 = N3.frac (7739149653337796511537815771713249294731540247704324135799155668881) (777243196205313496063950656511134203900573925621026828948244002113140625) := rfl
  have hBridge3 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt4 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge8 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge10 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge9.trans hBridge8
  have hInt11 : (777243196205313496063950656511134203900573925621026828948244002113140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7739149653337796511537815771713249294731540247704324135799155668881 : Int) * (19780218359579575821361 : Int) * (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 : Int) = (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041 : Int) * 777243196205313496063950656511134203900573925621026828948244002113140625 * 919430648119076083967025 := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogP3 * (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041) (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041 : Int) * 714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 = (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041 : Int) * 714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 := rfl
  have hBridge19 : (q11EdgeS001G023082F04LogP3 * (q11EdgeS001G023082F04LogY ^ 2)) = q11EdgeS001G023082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 3 q11EdgeS001G023082F04LogP3 q11EdgeS001G023082F04LogP4 q11EdgeS001G023082F04LogP3_exact hBridge19
theorem q11EdgeS001G023082F04LogP5_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F04LogP5 := by
  have hBridge1 : q11EdgeS001G023082F04LogP5 = N3.frac (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801) (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625) := rfl
  have hBridge2 : q11EdgeS001G023082F04LogP4 = N3.frac (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041) (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625) := rfl
  have hBridge3 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt4 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge8 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge10 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge9.trans hBridge8
  have hInt11 : (714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153082070060486192203095410678762576672295220914148666283677131153976053337201004922767041 : Int) * (19780218359579575821361 : Int) * (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 : Int) = (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801 : Int) * 714621215633193604823366398264831985521135002506127717807106858977739628922427164596631687890625 * 919430648119076083967025 := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogP4 * (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801) (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801 : Int) * 657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 = (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801 : Int) * 657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 := rfl
  have hBridge19 : (q11EdgeS001G023082F04LogP4 * (q11EdgeS001G023082F04LogY ^ 2)) = q11EdgeS001G023082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 4 q11EdgeS001G023082F04LogP4 q11EdgeS001G023082F04LogP5 q11EdgeS001G023082F04LogP4_exact hBridge19
theorem q11EdgeS001G023082F04LogP6_exact : (q11EdgeS001G023082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F04LogP6 := by
  have hBridge1 : q11EdgeS001G023082F04LogP6 = N3.frac (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161) (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625) := rfl
  have hBridge2 : q11EdgeS001G023082F04LogP5 = N3.frac (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801) (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625) := rfl
  have hBridge3 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hInt4 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge8 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge10 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge9.trans hBridge8
  have hInt11 : (657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3027996772732875885972618930733812507266272486287958452474147350207752846782764328120399418993173031156434562801 : Int) * (19780218359579575821361 : Int) * (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 : Int) = (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161 : Int) * 657044647449269222269559333388765971342333853820709252165349846287835555237346879186788533686284402106751915404306640625 * 919430648119076083967025 := rfl
  have hBridge15 : (q11EdgeS001G023082F04LogP5 * (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161) (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161 : Int) * 604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 = (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161 : Int) * 604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 := rfl
  have hBridge19 : (q11EdgeS001G023082F04LogP5 * (q11EdgeS001G023082F04LogY ^ 2)) = q11EdgeS001G023082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04LogY ^ 2) 5 q11EdgeS001G023082F04LogP5 q11EdgeS001G023082F04LogP6 q11EdgeS001G023082F04LogP5_exact hBridge19
def q11EdgeS001G023082F04LogPositive : QI := ⟨((2123927638267 : Rat) / 549755813888), ((2123927638301 : Rat) / 549755813888)⟩
theorem q11EdgeS001G023082F04LogPositive_exact : logPos q11EdgeS001G023082F04LogArgument q11EdgeS001G023082F04LogK = q11EdgeS001G023082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082F04LogArgument q11EdgeS001G023082F04LogK q11EdgeS001G023082F04LogDown q11EdgeS001G023082F04LogUp q11EdgeS001G023082F04LogY q11EdgeS001G023082F04LogH0 q11EdgeS001G023082F04LogP6 q11EdgeS001G023082F04LogPositive
    q11EdgeS001G023082F04LogDown_exact q11EdgeS001G023082F04LogUp_exact q11EdgeS001G023082F04LogY_exact q11EdgeS001G023082F04LogH0_exact q11EdgeS001G023082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04LogDown = N3.frac (409113649657) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G023082F04LogUp = N3.frac (818227299315) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082F04LogY = N3.frac (-140642164231) (958869463545) := rfl
  have hBridge7 : q11EdgeS001G023082F04LogH0 = N3.frac (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276) (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875) := rfl
  have hBridge8 : q11EdgeS001G023082F04LogP6 = N3.frac (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161) (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409113649657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409113649656 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958869463545 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958869463544 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140642164231 : Int) * 1 < (0 : Int) * 958869463545 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140642164230 rfl
  have hBridge16 : q11EdgeS001G023082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082F04LogY) = N3.frac (140642164231) (958869463545) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140642164231) (958869463545))
  have hInt18 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140642164231 : Int) * (7280000268748606852495050548268672668283026299388160266013736893607867194844124497732297793817882202725565327150918654276 : Int) * (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) = (-1023874993399065701801060891324249254125042369588241810949652631892821432130904634055476213391133565260340994563478744697206702401756 : Int) * 958869463545 * 7227491121941961444965152667276425684765672392027801773818848309166191107610815671054673870549128423174271069447373046875 := rfl
  have hBridge22 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0) = N3.frac (-1023874993399065701801060891324249254125042369588241810949652631892821432130904634055476213391133565260340994563478744697206702401756) (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1023874993399065701801060891324249254125042369588241810949652631892821432130904634055476213391133565260340994563478744697206702401756 : Int) * (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) = (-2047749986798131403602121782648498508250084739176483621899305263785642864261809268110952426782267130520681989126957489394413404803512 : Int) * 1 * 6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) = N3.frac (-2047749986798131403602121782648498508250084739176483621899305263785642864261809268110952426782267130520681989126957489394413404803512) (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579259741635106573470744224620767399153712838068407554303599367203196421562355800313505548721256588881222165014901558263119707293166314868371657017822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140642164231 : Int) * (59894437356758535919219101335272158693428450885123476199231537519507141757181749118021631171790166289106541383282563268974638511792161 : Int) * (579259741635106573470744224620767399153712838068407554303599367203196421562355800313505548721256588881222165014901558263119707293166314868371657017822265625 : Int) = (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * 958869463545 * 604106986047451451767510488972026198172877427492118764366568049339805531665118618503774274055382666327583957970270976466920842090363301025390625 := rfl
  have hBridge32 : ((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) = N3.frac (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191) (579259741635106573470744224620767399153712838068407554303599367203196421562355800313505548721256588881222165014901558263119707293166314868371657017822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958869463545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140642164231 : Int) * (-140642164231 : Int) * (919430648119076083967025 : Int) = (19780218359579575821361 : Int) * 958869463545 * 958869463545 := rfl
  have hBridge37 : (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) = N3.frac (19780218359579575821361) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082F04LogY ^ 2) = (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogY) := pow_two q11EdgeS001G023082F04LogY
  have hBridge39 : (q11EdgeS001G023082F04LogY ^ 2) = N3.frac (19780218359579575821361) (919430648119076083967025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919430648119076083967025 - (19780218359579575821361 : Int) * 1) * (919430648119076083967025 : Int) = (899650429759496508145664 : Int) * 1 * 919430648119076083967025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2)) = N3.frac (899650429759496508145664) (919430648119076083967025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (579259741635106573470744224620767399153712838068407554303599367203196421562355800313505548721256588881222165014901558263119707293166314868371657017822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919430648119076083967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (566797807502395197561890629243058246965875587878364268766546118514128582546738947533476291851847815986345173810636406053842766594028452583781171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899650429759496508145664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * 919430648119076083967025 * (566797807502395197561890629243058246965875587878364268766546118514128582546738947533476291851847815986345173810636406053842766594028452583781171200000000000 : Int) = (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * 579259741635106573470744224620767399153712838068407554303599367203196421562355800313505548721256588881222165014901558263119707293166314868371657017822265625 * (899650429759496508145664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))) = N3.frac (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191) (566797807502395197561890629243058246965875587878364268766546118514128582546738947533476291851847815986345173810636406053842766594028452583781171200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (566797807502395197561890629243058246965875587878364268766546118514128582546738947533476291851847815986345173810636406053842766594028452583781171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * (283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 : Int) = (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * 1 * 566797807502395197561890629243058246965875587878364268766546118514128582546738947533476291851847815986345173810636406053842766594028452583781171200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2)))) = N3.frac (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191) (283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G023082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G023082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G023082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818227299315 : Int) * 549755813888 - (409113649657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G023082F04LogUp - q11EdgeS001G023082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818227299314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409113649657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818227299314 : Int) = (1 : Int) * 1099511627776 * (409113649657 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082F04LogUp - q11EdgeS001G023082F04LogDown) / q11EdgeS001G023082F04LogDown) = N3.frac (1) (818227299314) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (623477588252634717318079692167364071662463146666200695643200730365541440801412842286823921037032597584979691191700046659227043253431297842159288320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2047749986798131403602121782648498508250084739176483621899305263785642864261809268110952426782267130520681989126957489394413404803512 : Int) * 283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 - (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * 6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875) * (623477588252634717318079692167364071662463146666200695643200730365541440801412842286823921037032597584979691191700046659227043253431297842159288320000000000 : Int) = (-184225915584826325067308802513224192602350457408628332250389019696100046731337005379642936605519205185851715505216407704767830494390652830253889615840342217 : Int) * 6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 * 283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) = N3.frac (-184225915584826325067308802513224192602350457408628332250389019696100046731337005379642936605519205185851715505216407704767830494390652830253889615840342217) (623477588252634717318079692167364071662463146666200695643200730365541440801412842286823921037032597584979691191700046659227043253431297842159288320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (623477588252634717318079692167364071662463146666200695643200730365541440801412842286823921037032597584979691191700046659227043253431297842159288320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30443241613898179556546859969109573811643708333310580841953160662379953164131486439786324269386357303954086483969728840782570471358950089949184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-184225915584826325067308802513224192602350457408628332250389019696100046731337005379642936605519205185851715505216407704767830494390652830253889615840342217 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 623477588252634717318079692167364071662463146666200695643200730365541440801412842286823921037032597584979691191700046659227043253431297842159288320000000000) * (30443241613898179556546859969109573811643708333310580841953160662379953164131486439786324269386357303954086483969728840782570471358950089949184000000000000000000000 : Int) = (117614476516256985967751691125885036282621470367331712803248995023989674181500070410519345218992674427853493386571784843627324126164954446461067761041400690305541243 : Int) * 623477588252634717318079692167364071662463146666200695643200730365541440801412842286823921037032597584979691191700046659227043253431297842159288320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogK : Rat) * L2.lo)) = N3.frac (117614476516256985967751691125885036282621470367331712803248995023989674181500070410519345218992674427853493386571784843627324126164954446461067761041400690305541243) (30443241613898179556546859969109573811643708333310580841953160662379953164131486439786324269386357303954086483969728840782570471358950089949184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2047749986798131403602121782648498508250084739176483621899305263785642864261809268110952426782267130520681989126957489394413404803512 : Int) * 283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 + (8423683295252575546561925399267578336043058569833453254325941575813161797190953483172637653073421541503322019484024181153779336549330537500393191 : Int) * 6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875) * (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 : Int) = (-307043192579603530946995783513919534742621854550064790905203042295109839662931822453337902132599332520547767871002984698396873495523372915728058751397686961 : Int) * 6930220534872738749358808979290372172576319565574915221587278504219915973605732189144074318618371545696425046407416033066523388671875 * 283398903751197598780945314621529123482937793939182134383273059257064291273369473766738145925923907993172586905318203026921383297014226291890585600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) = N3.frac (-307043192579603530946995783513919534742621854550064790905203042295109839662931822453337902132599332520547767871002984698396873495523372915728058751397686961) (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818227299314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-307043192579603530946995783513919534742621854550064790905203042295109839662931822453337902132599332520547767871002984698396873495523372915728058751397686961 : Int) * 818227299314 + (1 : Int) * 1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000) * (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 : Int) = (-307043192578333554603471685788033752319771154186592417119680303593683068275827040070468371724044312342172967244078478453343641104957537287066093951397686961 : Int) * 1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 * 818227299314 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogUp - q11EdgeS001G023082F04LogDown) / q11EdgeS001G023082F04LogDown)) = N3.frac (-307043192578333554603471685788033752319771154186592417119680303593683068275827040070468371724044312342172967244078478453343641104957537287066093951397686961) (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10147747204632726518848953323036524603881236111103526947317720220793317721377162146595441423128785767984695494656576280260856823786316696649728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-307043192578333554603471685788033752319771154186592417119680303593683068275827040070468371724044312342172967244078478453343641104957537287066093951397686961 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000) * (10147747204632726518848953323036524603881236111103526947317720220793317721377162146595441423128785767984695494656576280260856823786316696649728000000000000000000000 : Int) = (39204825506034656004695984551237716350626366474163908603826416577330663039987327925243999874688656691352676159537462073824204460976962854841996472178551496824714199 : Int) * 1039129313754391195530132820278940119437438577777001159405334550609235734669021403811373201728387662641632818652833411098711738755718829736932147200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogUp - q11EdgeS001G023082F04LogDown) / q11EdgeS001G023082F04LogDown)) + ((q11EdgeS001G023082F04LogK : Rat) * L2.hi)) = N3.frac (39204825506034656004695984551237716350626366474163908603826416577330663039987327925243999874688656691352676159537462073824204460976962854841996472178551496824714199) (10147747204632726518848953323036524603881236111103526947317720220793317721377162146595441423128785767984695494656576280260856823786316696649728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30443241613898179556546859969109573811643708333310580841953160662379953164131486439786324269386357303954086483969728840782570471358950089949184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247855276534 : Int) * 30443241613898179556546859969109573811643708333310580841953160662379953164131486439786324269386357303954086483969728840782570471358950089949184000000000000000000000 ≤ (117614476516256985967751691125885036282621470367331712803248995023989674181500070410519345218992674427853493386571784843627324126164954446461067761041400690305541243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15016390239705208587307010339283772755182571943336706093684270517299261913730196066738335313987254115009710642883623688970194596302482226018013924895714883632365568 rfl
  have hInt115 : (117614476516256985967751691125885036282621470367331712803248995023989674181500070410519345218992674427853493386571784843627324126164954446461067761041400690305541243 : Int) * 1099511627776 < ((4247855276534 : Int)+1) * 30443241613898179556546859969109573811643708333310580841953160662379953164131486439786324269386357303954086483969728840782570471358950089949184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15426851374192970969239849629825801056461136389973874748268890145080691250401290373047988955399103188944375841086105151812375875056467863931170075104285116367634431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogK : Rat) * L2.lo))) = N3.frac (4247855276534) 1099511627776 := root129_rdn_cert (4247855276534 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10147747204632726518848953323036524603881236111103526947317720220793317721377162146595441423128785767984695494656576280260856823786316696649728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247855276602 : Int)-1) * 10147747204632726518848953323036524603881236111103526947317720220793317721377162146595441423128785767984695494656576280260856823786316696649728000000000000000000000 < (39204825506034656004695984551237716350626366474163908603826416577330663039987327925243999874688656691352676159537462073824204460976962854841996472178551496824714199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032479449586215775676053756496380306810969478703209563178459100767344627125407305643592604114496677653839551178068518938472197996600959274125187582804288469991423 rfl
  have hInt119 : (39204825506034656004695984551237716350626366474163908603826416577330663039987327925243999874688656691352676159537462073824204460976962854841996472178551496824714199 : Int) * 1099511627776 ≤ (4247855276602 : Int) * 10147747204632726518848953323036524603881236111103526947317720220793317721377162146595441423128785767984695494656576280260856823786316696649728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8115267755046510743172899566540144297070266632400317384139261120025973094251754840951848819014289090330855943478507761322384625789715737375602812417195711530008576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogUp - q11EdgeS001G023082F04LogDown) / q11EdgeS001G023082F04LogDown)) + ((q11EdgeS001G023082F04LogK : Rat) * L2.hi))) = N3.frac (4247855276602) 1099511627776 := root129_rup_cert (4247855276602 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082F04LogPositive.lo = N3.frac (2123927638267) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G023082F04LogPositive.hi = N3.frac (2123927638301) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247855276534 : Int) * 549755813888 = (2123927638267 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogK : Rat) * L2.lo))) = q11EdgeS001G023082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247855276602 : Int) * 549755813888 = (2123927638301 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082F04LogY * q11EdgeS001G023082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082F04LogY) * q11EdgeS001G023082F04LogP6) / ((1 : Rat) - (q11EdgeS001G023082F04LogY ^ 2))))) + ((q11EdgeS001G023082F04LogUp - q11EdgeS001G023082F04LogDown) / q11EdgeS001G023082F04LogDown)) + ((q11EdgeS001G023082F04LogK : Rat) * L2.hi))) = q11EdgeS001G023082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082F04LogValue : QI := ⟨((2123927638267 : Rat) / 549755813888), ((2123927638301 : Rat) / 549755813888)⟩
theorem q11EdgeS001G023082F04LogValue_exact : logI q11EdgeS001G023082F04LogArgument = q11EdgeS001G023082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082F04LogArgument q11EdgeS001G023082F04LogK q11EdgeS001G023082F04LogPositive q11EdgeS001G023082F04LogValue q11EdgeS001G023082F04LogK_exact q11EdgeS001G023082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04LogArgument = N3.frac (4673210285612991627693423368452947026235161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (4673210285612991627693423368452947026235161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4673210285612991627693423368452947026235160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F04LogPositive.lo = N3.frac (2123927638267) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G023082F04LogPositive.hi = N3.frac (2123927638301) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G023082F04LogValue.lo = N3.frac (2123927638267) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G023082F04LogValue.hi = N3.frac (2123927638301) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123927638267 : Int) * 549755813888 = (2123927638267 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G023082F04LogPositive.lo = q11EdgeS001G023082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123927638301 : Int) * 549755813888 = (2123927638301 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G023082F04LogPositive.hi = q11EdgeS001G023082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082F04AtanMagnitude : Rat := ((2161479488711677460869 : Rat) / 34881305762500000000)
def q11EdgeS001G023082F04AtanReduced : Rat := ((34881305762500000000 : Rat) / 2161479488711677460869)
def q11EdgeS001G023082F04AtanRatio : Rat := ((34881305762500000000 : Rat) / 2161479488711677460869)
def q11EdgeS001G023082F04AtanDown : Rat := ((1108974243 : Rat) / 68719476736)
def q11EdgeS001G023082F04AtanUp : Rat := ((17743587889 : Rat) / 1099511627776)
def q11EdgeS001G023082F04AtanIndex : Nat := 0
theorem q11EdgeS001G023082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082F04AtanArgument = q11EdgeS001G023082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082F04AtanArgument = N3.frac (2161479488711677460869) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (2161479488711677460869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161479488711677460869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082F04AtanMagnitude = N3.frac (2161479488711677460869) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161479488711677460869 : Int) * 34881305762500000000 = (2161479488711677460869 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082F04AtanArgument = q11EdgeS001G023082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082F04AtanMagnitude = q11EdgeS001G023082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G023082F04AtanMagnitude = N3.frac (2161479488711677460869) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (2161479488711677460869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2126598182949177460868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (2161479488711677460869 : Int) = (34881305762500000000 : Int) * 1 * (2161479488711677460869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082F04AtanMagnitude) = N3.frac (34881305762500000000) (2161479488711677460869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082F04AtanReduced = N3.frac (34881305762500000000) (2161479488711677460869) := rfl
  have hInt14 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 2161479488711677460869 = (34881305762500000000 : Int) * 2161479488711677460869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082F04AtanMagnitude) = q11EdgeS001G023082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082F04AtanIndex_exact : atIdx q11EdgeS001G023082F04AtanReduced = q11EdgeS001G023082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G023082F04AtanReduced = N3.frac (34881305762500000000) (2161479488711677460869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2161479488711677460869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161479488711677460868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 2161479488711677460869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882429042611677460868 rfl
  have hBridge13 : q11EdgeS001G023082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082F04AtanIndex]
theorem q11EdgeS001G023082F04AtanRatio_exact : (q11EdgeS001G023082F04AtanReduced - (q11EdgeS001G023082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082F04AtanReduced * ((q11EdgeS001G023082F04AtanIndex : Rat) / 4)) = q11EdgeS001G023082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G023082F04AtanReduced = N3.frac (34881305762500000000) (2161479488711677460869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 2161479488711677460869) * (2161479488711677460869 : Int) = (34881305762500000000 : Int) * 2161479488711677460869 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082F04AtanReduced - ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (2161479488711677460869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2161479488711677460869 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082F04AtanReduced * ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082F04AtanReduced * ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (2161479488711677460869 : Int) = (34881305762500000000 : Int) * 2161479488711677460869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F04AtanReduced - ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F04AtanReduced * ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (2161479488711677460869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082F04AtanRatio = N3.frac (34881305762500000000) (2161479488711677460869) := rfl
  have hInt35 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2161479488711677460869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 2161479488711677460869 = (34881305762500000000 : Int) * 2161479488711677460869 := rfl
  have hBridge38 : ((q11EdgeS001G023082F04AtanReduced - ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F04AtanReduced * ((q11EdgeS001G023082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082F04AtanDown_exact : rdn q11EdgeS001G023082F04AtanRatio = q11EdgeS001G023082F04AtanDown := by
  have hBridge1 : q11EdgeS001G023082F04AtanRatio = N3.frac (34881305762500000000) (2161479488711677460869) := rfl
  have hInt2 : 0 < (2161479488711677460869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17743587888 : Int) * 2161479488711677460869 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1813790940362217645328 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((17743587888 : Int)+1) * 2161479488711677460869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347688548349459815540 rfl
  have hBridge5 : (rdn q11EdgeS001G023082F04AtanRatio) = N3.frac (17743587888) 1099511627776 := root129_rdn_cert (17743587888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17743587888 : Int) * 68719476736 = (1108974243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082F04AtanRatio) = q11EdgeS001G023082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082F04AtanUp_exact : rup q11EdgeS001G023082F04AtanRatio = q11EdgeS001G023082F04AtanUp := by
  have hBridge1 : q11EdgeS001G023082F04AtanRatio = N3.frac (34881305762500000000) (2161479488711677460869) := rfl
  have hInt2 : 0 < (2161479488711677460869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17743587889 : Int)-1) * 2161479488711677460869 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813790940362217645327 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (17743587889 : Int) * 2161479488711677460869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347688548349459815541 rfl
  have hBridge5 : (rup q11EdgeS001G023082F04AtanRatio) = N3.frac (17743587889) 1099511627776 := root129_rup_cert (17743587889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F04AtanUp = N3.frac (17743587889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17743587889 : Int) * 1099511627776 = (17743587889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082F04AtanRatio) = q11EdgeS001G023082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082F04AtanH0 : Rat := ((904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957 : Rat) / (385 * 2 ^ 360))
def q11EdgeS001G023082F04AtanH1 : Rat := ((191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS001G023082F04AtanH2 : Rat := ((8107538334566730326307173449825209106128111829680567606395482633877 : Rat) / (385 * 2 ^ 216))
def q11EdgeS001G023082F04AtanH3 : Rat := ((245258519850503416506379921737933860364569271 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G023082F04AtanH4 : Rat := ((51934962896721360543215 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G023082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F04AtanP1 : Rat := ((1229823871637423049 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G023082F04AtanP2 : Rat := ((1512466755249260804577913501396456401 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G023082F04AtanP3 : Rat := ((1860067720663536663216704680440800698878943267920986649 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G023082F04AtanP4 : Rat := ((2287555685734227385559422904954401546973953215624724822548717479893872801 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G023082F04AtanP5 : Rat := ((2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G023082F04AtanP6 : Rat := ((3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G023082F04AtanH6_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 6 0 = q11EdgeS001G023082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082F04AtanH5_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 5 1 = q11EdgeS001G023082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1229823871637423049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH6)) = q11EdgeS001G023082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F04AtanDown ^ 2) 5 0 q11EdgeS001G023082F04AtanH6 q11EdgeS001G023082F04AtanH5 q11EdgeS001G023082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c363365e09a296fc : q11EdgeS001G023082F04AtanH4 = N3.frac (51934962896721360543215) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanH4_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 4 2 = q11EdgeS001G023082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH4 = N3.frac (51934962896721360543215) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c363365e09a296fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1229823871637423049 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-1229823871637423049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH5) = N3.frac (-1229823871637423049) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-1229823871637423049 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51934962896721360543215 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH5)) = N3.frac (51934962896721360543215) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51934962896721360543215 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51934962896721360543215 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH5)) = q11EdgeS001G023082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F04AtanDown ^ 2) 4 1 q11EdgeS001G023082F04AtanH5 q11EdgeS001G023082F04AtanH4 q11EdgeS001G023082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ca950135be1eb3c : q11EdgeS001G023082F04AtanH3 = N3.frac (245258519850503416506379921737933860364569271) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanH3_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 3 3 = q11EdgeS001G023082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH3 = N3.frac (245258519850503416506379921737933860364569271) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1ca950135be1eb3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F04AtanH4 = N3.frac (51934962896721360543215) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c363365e09a296fc
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1229823871637423049 : Int) * (51934962896721360543215 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-7096761904776864358997037314016600173615 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH4) = N3.frac (-7096761904776864358997037314016600173615) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-7096761904776864358997037314016600173615 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245258519850503416506379921737933860364569271 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH4)) = N3.frac (245258519850503416506379921737933860364569271) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245258519850503416506379921737933860364569271 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245258519850503416506379921737933860364569271 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH4)) = q11EdgeS001G023082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F04AtanDown ^ 2) 3 2 q11EdgeS001G023082F04AtanH4 q11EdgeS001G023082F04AtanH3 q11EdgeS001G023082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5eb46a3af25d508 : q11EdgeS001G023082F04AtanH2 = N3.frac (8107538334566730326307173449825209106128111829680567606395482633877) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanH2_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 2 4 = q11EdgeS001G023082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH2 = N3.frac (8107538334566730326307173449825209106128111829680567606395482633877) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e5eb46a3af25d508
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F04AtanH3 = N3.frac (245258519850503416506379921737933860364569271) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1ca950135be1eb3c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1229823871637423049 : Int) * (245258519850503416506379921737933860364569271 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-301624782434609886502936363482836485362103232342792037292527279 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH3) = N3.frac (-301624782434609886502936363482836485362103232342792037292527279) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-301624782434609886502936363482836485362103232342792037292527279 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8107538334566730326307173449825209106128111829680567606395482633877 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH3)) = N3.frac (8107538334566730326307173449825209106128111829680567606395482633877) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8107538334566730326307173449825209106128111829680567606395482633877 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8107538334566730326307173449825209106128111829680567606395482633877 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH3)) = q11EdgeS001G023082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F04AtanDown ^ 2) 2 3 q11EdgeS001G023082F04AtanH3 q11EdgeS001G023082F04AtanH2 q11EdgeS001G023082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1ae910a53ce49b6 : q11EdgeS001G023082F04AtanH1 = N3.frac (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanH1_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 1 5 = q11EdgeS001G023082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH1 = N3.frac (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c1ae910a53ce49b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F04AtanH2 = N3.frac (8107538334566730326307173449825209106128111829680567606395482633877) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e5eb46a3af25d508
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1229823871637423049 : Int) * (8107538334566730326307173449825209106128111829680567606395482633877 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-9970844184065681202816088525687946347242357617789393974262452909427128318179428030973 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH2) = N3.frac (-9970844184065681202816088525687946347242357617789393974262452909427128318179428030973) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-9970844184065681202816088525687946347242357617789393974262452909427128318179428030973 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH2)) = N3.frac (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH2)) = q11EdgeS001G023082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F04AtanDown ^ 2) 1 4 q11EdgeS001G023082F04AtanH2 q11EdgeS001G023082F04AtanH1 q11EdgeS001G023082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7bed6c1071a961a : q11EdgeS001G023082F04AtanH0 = N3.frac (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanH0_exact : hsum (-q11EdgeS001G023082F04AtanDown ^ 2) 0 6 = q11EdgeS001G023082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge8 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (-1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F04AtanH0 = N3.frac (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b7bed6c1071a961a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F04AtanH1 = N3.frac (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c1ae910a53ce49b6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1229823871637423049 : Int) * (191439533485215660186213717270948959599633890984125503032655843745138124964870811296133641 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-78478969418416671871104565715300753588905535648088559921425979302383713587224227568124190711809819452563803 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH1) = N3.frac (-78478969418416671871104565715300753588905535648088559921425979302383713587224227568124190711809819452563803) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-78478969418416671871104565715300753588905535648088559921425979302383713587224227568124190711809819452563803 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH1)) = N3.frac (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F04AtanDown ^ 2)) * q11EdgeS001G023082F04AtanH1)) = q11EdgeS001G023082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F04AtanDown ^ 2) 0 5 q11EdgeS001G023082F04AtanH1 q11EdgeS001G023082F04AtanH0 q11EdgeS001G023082F04AtanH1_exact hBridge33
theorem q11EdgeS001G023082F04AtanP0_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d7eed786a7b83c8 : q11EdgeS001G023082F04AtanP1 = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanP1_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP1 = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6d7eed786a7b83c8
  have hBridge2 : q11EdgeS001G023082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge10 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1229823871637423049 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04AtanP0 * (q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1229823871637423049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (1229823871637423049 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F04AtanP0 * (q11EdgeS001G023082F04AtanDown ^ 2)) = q11EdgeS001G023082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04AtanDown ^ 2) 0 q11EdgeS001G023082F04AtanP0 q11EdgeS001G023082F04AtanP1 q11EdgeS001G023082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3dc48d0064142b30 : q11EdgeS001G023082F04AtanP2 = N3.frac (1512466755249260804577913501396456401) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanP2_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP2 = N3.frac (1512466755249260804577913501396456401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3dc48d0064142b30
  have hBridge2 : q11EdgeS001G023082F04AtanP1 = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6d7eed786a7b83c8
  have hBridge3 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge10 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1229823871637423049 : Int) * (1229823871637423049 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1512466755249260804577913501396456401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04AtanP1 * (q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (1512466755249260804577913501396456401) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1512466755249260804577913501396456401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1512466755249260804577913501396456401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F04AtanP1 * (q11EdgeS001G023082F04AtanDown ^ 2)) = q11EdgeS001G023082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04AtanDown ^ 2) 1 q11EdgeS001G023082F04AtanP1 q11EdgeS001G023082F04AtanP2 q11EdgeS001G023082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8d38b630c9956e6 : q11EdgeS001G023082F04AtanP3 = N3.frac (1860067720663536663216704680440800698878943267920986649) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanP3_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP3 = N3.frac (1860067720663536663216704680440800698878943267920986649) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b8d38b630c9956e6
  have hBridge2 : q11EdgeS001G023082F04AtanP2 = N3.frac (1512466755249260804577913501396456401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3dc48d0064142b30
  have hBridge3 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge10 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1512466755249260804577913501396456401 : Int) * (1229823871637423049 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1860067720663536663216704680440800698878943267920986649 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04AtanP2 * (q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (1860067720663536663216704680440800698878943267920986649) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1860067720663536663216704680440800698878943267920986649 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1860067720663536663216704680440800698878943267920986649 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F04AtanP2 * (q11EdgeS001G023082F04AtanDown ^ 2)) = q11EdgeS001G023082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04AtanDown ^ 2) 2 q11EdgeS001G023082F04AtanP2 q11EdgeS001G023082F04AtanP3 q11EdgeS001G023082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_88369b4873f3af32 : q11EdgeS001G023082F04AtanP4 = N3.frac (2287555685734227385559422904954401546973953215624724822548717479893872801) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanP4_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP4 = N3.frac (2287555685734227385559422904954401546973953215624724822548717479893872801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_88369b4873f3af32
  have hBridge2 : q11EdgeS001G023082F04AtanP3 = N3.frac (1860067720663536663216704680440800698878943267920986649) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b8d38b630c9956e6
  have hBridge3 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge10 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1860067720663536663216704680440800698878943267920986649 : Int) * (1229823871637423049 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2287555685734227385559422904954401546973953215624724822548717479893872801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04AtanP3 * (q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (2287555685734227385559422904954401546973953215624724822548717479893872801) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2287555685734227385559422904954401546973953215624724822548717479893872801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2287555685734227385559422904954401546973953215624724822548717479893872801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F04AtanP3 * (q11EdgeS001G023082F04AtanDown ^ 2)) = q11EdgeS001G023082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04AtanDown ^ 2) 3 q11EdgeS001G023082F04AtanP3 q11EdgeS001G023082F04AtanP4 q11EdgeS001G023082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21bdf821fdeb4f24 : q11EdgeS001G023082F04AtanP5 = N3.frac (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanP5_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP5 = N3.frac (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_21bdf821fdeb4f24
  have hBridge2 : q11EdgeS001G023082F04AtanP4 = N3.frac (2287555685734227385559422904954401546973953215624724822548717479893872801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_88369b4873f3af32
  have hBridge3 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge10 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2287555685734227385559422904954401546973953215624724822548717479893872801 : Int) * (1229823871637423049 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04AtanP4 * (q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F04AtanP4 * (q11EdgeS001G023082F04AtanDown ^ 2)) = q11EdgeS001G023082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04AtanDown ^ 2) 4 q11EdgeS001G023082F04AtanP4 q11EdgeS001G023082F04AtanP5 q11EdgeS001G023082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee66d29858b78795 : q11EdgeS001G023082F04AtanP6 = N3.frac (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanP6_exact : (q11EdgeS001G023082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G023082F04AtanP6 = N3.frac (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_ee66d29858b78795
  have hBridge2 : q11EdgeS001G023082F04AtanP5 = N3.frac (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_21bdf821fdeb4f24
  have hBridge3 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1108974243 : Int) * (1108974243 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1229823871637423049 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F04AtanDown ^ 2) = (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanDown) := pow_two q11EdgeS001G023082F04AtanDown
  have hBridge10 : (q11EdgeS001G023082F04AtanDown ^ 2) = N3.frac (1229823871637423049) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2813290590015867720460896001259673107744367319854950746863518353383434764380981268231590249 : Int) * (1229823871637423049 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F04AtanP5 * (q11EdgeS001G023082F04AtanDown ^ 2)) = N3.frac (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F04AtanP5 * (q11EdgeS001G023082F04AtanDown ^ 2)) = q11EdgeS001G023082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F04AtanDown ^ 2) 5 q11EdgeS001G023082F04AtanP5 q11EdgeS001G023082F04AtanP6 q11EdgeS001G023082F04AtanP5_exact hBridge19
def q11EdgeS001G023082F04AtanSeries : QI := ⟨((4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Rat) / (385 * 2 ^ 468)), ((4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS001G023082F04AtanShifted : QI := ⟨((4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Rat) / (385 * 2 ^ 468)), ((4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS001G023082F04AtanPositive : QI := ⟨((8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701 : Rat) / (7343292236328125 * 2 ^ 468)), ((8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707 : Rat) / (7343292236328125 * 2 ^ 468))⟩
def q11EdgeS001G023082F04AtanValue : QI := ⟨((854683389171 : Rat) / 549755813888), ((213670847293 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f4798669162b66eb : q11EdgeS001G023082F04AtanSeries.lo = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e5d5eab6864c9a2 : q11EdgeS001G023082F04AtanSeries.hi = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanSeries_exact : atser q11EdgeS001G023082F04AtanRatio = q11EdgeS001G023082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082F04AtanRatio q11EdgeS001G023082F04AtanDown q11EdgeS001G023082F04AtanUp q11EdgeS001G023082F04AtanH0 q11EdgeS001G023082F04AtanP6 q11EdgeS001G023082F04AtanSeries
    q11EdgeS001G023082F04AtanDown_exact q11EdgeS001G023082F04AtanUp_exact q11EdgeS001G023082F04AtanH0_exact q11EdgeS001G023082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04AtanDown = N3.frac (1108974243) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G023082F04AtanUp = N3.frac (17743587889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082F04AtanH0 = N3.frac (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b7bed6c1071a961a
  have hBridge7 : q11EdgeS001G023082F04AtanP6 = N3.frac (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_ee66d29858b78795
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1108974243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1108974243 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1108974243 : Int) * (904110415398507376065578925198179454786048875794055061662385598060598090955537026505955990187424140847842401957 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (1002635163504975260702241706928404685849511278994713235907362390183354036044661820627913479209414114716661405893565793551 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanH0) = N3.frac (1002635163504975260702241706928404685849511278994713235907362390183354036044661820627913479209414114716661405893565793551) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1108974243 : Int) * (3459851925454444657012088385154456071955626568831630815619934192848132744888119755679385322119100973636249201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3836886669922935194495375358775755360473744503760745178207589097223574024725814725747891288302341158078822415038329843 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) = N3.frac (3836886669922935194495375358775755360473744503760745178207589097223574024725814725747891288302341158078822415038329843) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3836886669922935194495375358775755360473744503760745178207589097223574024725814725747891288302341158078822415038329843 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (295145128455610399576567335290442720036441884904672706015968392094121078825062671211376252946333935236832493464486911 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) / (13 : Rat)) = N3.frac (295145128455610399576567335290442720036441884904672706015968392094121078825062671211376252946333935236832493464486911) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((1002635163504975260702241706928404685849511278994713235907362390183354036044661820627913479209414114716661405893565793551 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (295145128455610399576567335290442720036441884904672706015968392094121078825062671211376252946333935236832493464486911 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanH0) - ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) / (13 : Rat))) = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((1002635163504975260702241706928404685849511278994713235907362390183354036044661820627913479209414114716661405893565793551 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (295145128455610399576567335290442720036441884904672706015968392094121078825062671211376252946333935236832493464486911 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (4734810690682421682404999760888215172439305035227637244416420706649863059419263237887395060029902961853750920919886368312026156456079041135231 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanH0) + ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) / (13 : Rat))) = N3.frac (4734810690682421682404999760888215172439305035227637244416420706649863059419263237887395060029902961853750920919886368312026156456079041135231) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17743587889 : Int) * 68719476736 - (1108974243 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G023082F04AtanUp - q11EdgeS001G023082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((4734810690682421682404999760888215172439305035227637244416420706649863059419263237887395060029902961853750920919886368312026156456079041135231 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 468 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * ((385 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanH0) + ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F04AtanUp - q11EdgeS001G023082F04AtanDown)) = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082F04AtanSeries.lo = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f4798669162b66eb
  have hBridge52 : q11EdgeS001G023082F04AtanSeries.hi = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e5d5eab6864c9a2
  have hInt53 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanH0) - ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) / (13 : Rat))) = q11EdgeS001G023082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanH0) + ((q11EdgeS001G023082F04AtanDown * q11EdgeS001G023082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F04AtanUp - q11EdgeS001G023082F04AtanDown)) = q11EdgeS001G023082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5ccfd152c1b5ed73 : q11EdgeS001G023082F04AtanShifted.lo = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dbf62d033579486 : q11EdgeS001G023082F04AtanShifted.hi = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanShifted_exact : atanS q11EdgeS001G023082F04AtanReduced = q11EdgeS001G023082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082F04AtanReduced q11EdgeS001G023082F04AtanRatio q11EdgeS001G023082F04AtanIndex q11EdgeS001G023082F04AtanSeries q11EdgeS001G023082F04AtanShifted
    q11EdgeS001G023082F04AtanIndex_exact q11EdgeS001G023082F04AtanRatio_exact q11EdgeS001G023082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04AtanSeries.lo = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f4798669162b66eb
  have hBridge5 : q11EdgeS001G023082F04AtanSeries.hi = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e5d5eab6864c9a2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082F04AtanSeries.lo) = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082F04AtanSeries.hi) = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082F04AtanShifted.lo = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ccfd152c1b5ed73
  have hBridge17 : q11EdgeS001G023082F04AtanShifted.hi = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1dbf62d033579486
  have hInt18 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082F04AtanSeries.lo) = q11EdgeS001G023082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082F04AtanSeries.hi) = q11EdgeS001G023082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_40cdf5bb28b5e642 : q11EdgeS001G023082F04AtanPositive.lo = N3.frac (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aed59a4efe053345 : q11EdgeS001G023082F04AtanPositive.hi = N3.frac (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F04AtanPositive_exact : atanP q11EdgeS001G023082F04AtanMagnitude = q11EdgeS001G023082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082F04AtanMagnitude q11EdgeS001G023082F04AtanReduced q11EdgeS001G023082F04AtanShifted q11EdgeS001G023082F04AtanPositive
    q11EdgeS001G023082F04AtanReduced_exact q11EdgeS001G023082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04AtanMagnitude = N3.frac (2161479488711677460869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (2161479488711677460869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2126598182949177460868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082F04AtanShifted.lo = N3.frac (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ccfd152c1b5ed73
  have hBridge24 : q11EdgeS001G023082F04AtanShifted.hi = N3.frac (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1dbf62d033579486
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (4734810690949291140464128191122637537663076841683394312921343052010021719053420538763686526247500498441274355311760272367061250244617803825791 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701 : Int) * 100000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F04AtanShifted.hi) = N3.frac (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (4734810690682421682404772499139304352431631078379463603521992646398486461435630942225482586799207663596918161205117691181893795436111386213761 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707 : Int) * 200000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F04AtanShifted.lo) = N3.frac (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082F04AtanPositive.lo = N3.frac (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40cdf5bb28b5e642
  have hBridge46 : q11EdgeS001G023082F04AtanPositive.hi = N3.frac (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aed59a4efe053345
  have hInt47 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F04AtanShifted.hi) = q11EdgeS001G023082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F04AtanShifted.lo) = q11EdgeS001G023082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082F04AtanValue_exact : atanI q11EdgeS001G023082F04AtanArgument = q11EdgeS001G023082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082F04AtanArgument q11EdgeS001G023082F04AtanMagnitude q11EdgeS001G023082F04AtanPositive q11EdgeS001G023082F04AtanValue
    q11EdgeS001G023082F04AtanMagnitude_exact q11EdgeS001G023082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04AtanArgument = N3.frac (2161479488711677460869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (2161479488711677460869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161479488711677460869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F04AtanPositive.lo = N3.frac (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40cdf5bb28b5e642
  have hBridge10 : q11EdgeS001G023082F04AtanPositive.hi = N3.frac (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aed59a4efe053345
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1709366778342 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) ≤ (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2549597337626928069251840527611198020047472896270001124102342483415648955600616844315085191085782193701201791613773151914725686808017844145878799197432446976 rfl
  have hInt13 : (8700900759897793335135228997312017539478287314965360124913354026941018042867498473105011681844521645668403103224686178974602467115080677575769447280022976701 : Int) * 1099511627776 < ((1709366778342 : Int)+1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3047060839449244987977952793126436894475565581022347940065132050275273562872547165296585899410197261116669624754476418173490745732315007054121200802567553023 rfl
  have hBridge14 : (rdn q11EdgeS001G023082F04AtanPositive.lo) = N3.frac (1709366778342) 1099511627776 := root129_rdn_cert (1709366778342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1709366778344 : Int)-1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) < (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2549597368399647805478778200115554856409530479218500372331247498429204310787991372729686204290652502508444267173140796824781436604259626840944139176228421631 rfl
  have hInt17 : (8700900759902883466122901537083188908938314870499253276700770061719667579204300155399820587105197494457236685157776782219173076005250676372484905358251984707 : Int) * 1099511627776 ≤ (1709366778344 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3047060808676525251751015120622080058113507998073848691836227035261718207685172636881984886205326952309427149195108773263434995936073224359055860823771578368 rfl
  have hBridge18 : (rup q11EdgeS001G023082F04AtanPositive.hi) = N3.frac (1709366778344) 1099511627776 := root129_rup_cert (1709366778344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082F04AtanValue.lo = N3.frac (854683389171) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G023082F04AtanValue.hi = N3.frac (213670847293) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709366778342 : Int) * 549755813888 = (854683389171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082F04AtanPositive.lo) = q11EdgeS001G023082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709366778344 : Int) * 137438953472 = (213670847293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082F04AtanPositive.hi) = q11EdgeS001G023082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082F04 : EV := ⟨⟨((7259166737185 : Rat) / 1099511627776), ((7259166737421 : Rat) / 1099511627776)⟩, ⟨((2123927638267 : Rat) / 1099511627776), ((2123927638301 : Rat) / 1099511627776)⟩, ⟨((854683389171 : Rat) / 549755813888), ((213670847293 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G023082F04AtU_exact : edge q11EdgeS001G023082F04U q11EdgeS001G023082Y = q11EdgeS001G023082F04 := by
  refine q11Edge082_exact q11EdgeS001G023082F04U q11EdgeS001G023082Y q11EdgeS001G023082F04LogArgument q11EdgeS001G023082F04AtanArgument q11EdgeS001G023082F04LogValue q11EdgeS001G023082F04AtanValue q11EdgeS001G023082F04
    q11EdgeS001G023082F04LogArgument_exact q11EdgeS001G023082F04AtanArgument_exact q11EdgeS001G023082F04LogValue_exact q11EdgeS001G023082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F04U = N3.frac (2161479488711677460869) (313242445333504405000) := rfl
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
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (2161479488711677460869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161479488711677460869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082F04LogValue.lo = N3.frac (2123927638267) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G023082F04LogValue.hi = N3.frac (2123927638301) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123927638267 : Int) * (1099511627776 : Int) = (2123927638267 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) = N3.frac (2123927638267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123927638301 : Int) * (1099511627776 : Int) = (2123927638301 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) = N3.frac (2123927638301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082F04AtanValue.lo = N3.frac (854683389171) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G023082F04AtanValue.hi = N3.frac (213670847293) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123927638267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024416010491 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024416010491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2161479488711677460869 : Int) * (1024416010491 : Int) * (344413710957176123532016353280000 : Int) = (2214254194584143093827785745976679 : Int) * 313242445333504405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) - (1 : Rat))) = N3.frac (2214254194584143093827785745976679) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (854683389171 : Int) * (1076292846741175386037551104 : Int) = (186327953923771452486796875 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.lo) = N3.frac (186327953923771452486796875) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2214254194584143093827785745976679 : Int) * 1076292846741175386037551104 + (186327953923771452486796875 : Int) * 344413710957176123532016353280000) * (344413710957176123532016353280000 : Int) = (2273879139839749958623560745976679 : Int) * 344413710957176123532016353280000 * 1076292846741175386037551104 := rfl
  have hBridge57 : ((q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.lo)) = N3.frac (2273879139839749958623560745976679) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123927638301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024416010525 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024416010525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13776548438287044941280654131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2161479488711677460869 : Int) * (1024416010525 : Int) * (13776548438287044941280654131200 : Int) = (88570167786305335857759311185849 : Int) * 313242445333504405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) - (1 : Rat))) = N3.frac (88570167786305335857759311185849) (13776548438287044941280654131200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269073211685293846509387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (213670847293 : Int) * (269073211685293846509387776 : Int) = (46581988480997365161953125 : Int) * 62648489066700881 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.hi) = N3.frac (46581988480997365161953125) (269073211685293846509387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13776548438287044941280654131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269073211685293846509387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13776548438287044941280654131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((88570167786305335857759311185849 : Int) * 269073211685293846509387776 + (46581988480997365161953125 : Int) * 13776548438287044941280654131200) * (13776548438287044941280654131200 : Int) = (90955165596532400954051311185849 : Int) * 13776548438287044941280654131200 * 269073211685293846509387776 := rfl
  have hBridge77 : ((q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.hi)) = N3.frac (90955165596532400954051311185849) (13776548438287044941280654131200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344413710957176123532016353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7259166737185 : Int) * 344413710957176123532016353280000 ≤ (2273879139839749958623560745976679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312324873726275110395297507835904 rfl
  have hInt80 : (2273879139839749958623560745976679 : Int) * 1099511627776 < ((7259166737185 : Int)+1) * 344413710957176123532016353280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32088837230901013136718845444095 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.lo))) = N3.frac (7259166737185) 1099511627776 := root129_rdn_cert (7259166737185 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13776548438287044941280654131200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7259166737421 : Int)-1) * 13776548438287044941280654131200 < (90955165596532400954051311185849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10209994265251017633402217037823 rfl
  have hInt84 : (90955165596532400954051311185849 : Int) * 1099511627776 ≤ (7259166737421 : Int) * 13776548438287044941280654131200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3566554173036027307878437093376 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.hi))) = N3.frac (7259166737421) 1099511627776 := root129_rup_cert (7259166737421 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082F04.g.lo = N3.frac (7259166737185) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7259166737185 : Int) * 1099511627776 = (7259166737185 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.lo))) = q11EdgeS001G023082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082F04.g.hi = N3.frac (7259166737421) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7259166737421 : Int) * 1099511627776 = (7259166737421 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F04AtanValue.hi))) = q11EdgeS001G023082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082F04.l.lo = N3.frac (2123927638267) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123927638267 : Int) * 1099511627776 = (2123927638267 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.lo) = q11EdgeS001G023082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082F04.l.hi = N3.frac (2123927638301) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123927638301 : Int) * 1099511627776 = (2123927638301 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F04LogValue.hi) = q11EdgeS001G023082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082F04.a.lo = N3.frac (854683389171) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854683389171 : Int) * 549755813888 = (854683389171 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G023082F04AtanValue.lo = q11EdgeS001G023082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082F04.a.hi = N3.frac (213670847293) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213670847293 : Int) * 137438953472 = (213670847293 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G023082F04AtanValue.hi = q11EdgeS001G023082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082F04_exact : edge (q11EdgeS001G023082X + frequencyEdge 4) q11EdgeS001G023082Y = q11EdgeS001G023082F04 := by
  rw [q11EdgeS001G023082F04U_exact]
  exact q11EdgeS001G023082F04AtU_exact

end Li2Lean.P0.Q11Data
end
