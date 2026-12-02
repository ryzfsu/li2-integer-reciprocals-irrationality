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
def q11EdgeS001G023082F03U : Rat := ((1848237043378173055869 : Rat) / 313242445333504405000)
def q11EdgeS001G023082F03LogArgument : Rat := ((3417196874006987765892609820919297795345161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082F03AtanArgument : Rat := ((1848237043378173055869 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082F03U_exact : q11EdgeS001G023082X + frequencyEdge 3 = q11EdgeS001G023082F03U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 2 + (7 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (1848237043378173055869 : Int) * 313242445333504405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G023082X + frequencyEdge 3) = N3.frac (1848237043378173055869) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082F03U = N3.frac (1848237043378173055869) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1848237043378173055869 : Int) * 313242445333504405000 = (1848237043378173055869 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X + frequencyEdge 3) = q11EdgeS001G023082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082F03LogArgument_exact : q11EdgeS001G023082F03U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082F03LogArgument := by
  have hBridge1 : q11EdgeS001G023082F03U = N3.frac (1848237043378173055869) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848237043378173055869 : Int) * (1848237043378173055869 : Int) * (98120829558513495592165638154404025000000 : Int) = (3415980168515290750186203570919297795345161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082F03U * q11EdgeS001G023082F03U) = N3.frac (3415980168515290750186203570919297795345161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03U ^ 2) = (q11EdgeS001G023082F03U * q11EdgeS001G023082F03U) := pow_two q11EdgeS001G023082F03U
  have hBridge8 : (q11EdgeS001G023082F03U ^ 2) = N3.frac (3415980168515290750186203570919297795345161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3415980168515290750186203570919297795345161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (3417196874006987765892609820919297795345161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082F03U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (3417196874006987765892609820919297795345161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082F03LogArgument = N3.frac (3417196874006987765892609820919297795345161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3417196874006987765892609820919297795345161 : Int) * 98120829558513495592165638154404025000000 = (3417196874006987765892609820919297795345161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082F03U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082F03AtanArgument_exact : q11EdgeS001G023082F03U / q11EdgeS001G023082Y = q11EdgeS001G023082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G023082F03U = N3.frac (1848237043378173055869) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1848237043378173055869 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (1848237043378173055869 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082F03U / q11EdgeS001G023082Y) = N3.frac (1848237043378173055869) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082F03AtanArgument = N3.frac (1848237043378173055869) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848237043378173055869 : Int) * 34881305762500000000 = (1848237043378173055869 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082F03U / q11EdgeS001G023082Y) = q11EdgeS001G023082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082F03LogK : Int := 5
def q11EdgeS001G023082F03LogDown : Rat := ((1196626558001 : Rat) / 1099511627776)
def q11EdgeS001G023082F03LogUp : Rat := ((598313279001 : Rat) / 549755813888)
def q11EdgeS001G023082F03LogY : Rat := ((97114930225 : Rat) / 2296138185777)
theorem q11EdgeS001G023082F03LogK_exact : logRed q11EdgeS001G023082F03LogArgument = q11EdgeS001G023082F03LogK := by
  have hBridge1 : q11EdgeS001G023082F03LogArgument = N3.frac (3417196874006987765892609820919297795345161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41132187535635527524932561301717148744441 : Int) * 3417196874006987765892609820919297795345161 + (-1432486693195180403061903700283765060101015 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082F03LogArgument.num = (3417196874006987765892609820919297795345161 : Int) ∧ q11EdgeS001G023082F03LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (41132187535635527524932561301717148744441) (-1432486693195180403061903700283765060101015) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3417196874006987765892609820919297795345161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3417196874006987765892609820919297795345161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3417196874006987765892609820919297795345161 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3417196874006987765892609820919297795345161 : Int) * 1 * (3139866545872431858949300420940928800000000 : Int) = (3417196874006987765892609820919297795345161 : Int) * 98120829558513495592165638154404025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082F03LogArgument / pow2z (5 : Int)) = N3.frac (3417196874006987765892609820919297795345161) (3139866545872431858949300420940928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3139866545872431858949300420940928800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139866545872431858949300420940928799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3417196874006987765892609820919297795345161 : Int) * 3 ≤ (4 : Int) * 3139866545872431858949300420940928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2307875561468764138119372221005821813964517 rfl
  have hBridge42 : (q11EdgeS001G023082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3139866545872431858949300420940928800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139866545872431858949300420940928799999999 rfl
  have hInt45 : (2 : Int) * 3139866545872431858949300420940928800000000 ≤ (3417196874006987765892609820919297795345161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971857530276099579779228620876035786035483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G023082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3417196874006987765892609820919297795345161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G023082F03LogDown_exact : rdn (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK) = q11EdgeS001G023082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogArgument = N3.frac (3417196874006987765892609820919297795345161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139866545872431858949300420940928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3417196874006987765892609820919297795345161 : Int) * 1 * (3139866545872431858949300420940928800000000 : Int) = (3417196874006987765892609820919297795345161 : Int) * 98120829558513495592165638154404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK) = N3.frac (3417196874006987765892609820919297795345161) (3139866545872431858949300420940928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139866545872431858949300420940928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196626558001 : Int) * 3139866545872431858949300420940928800000000 ≤ (3417196874006987765892609820919297795345161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 664793065185746730376924002834758074791936 rfl
  have hInt18 : (3417196874006987765892609820919297795345161 : Int) * 1099511627776 < ((1196626558001 : Int)+1) * 3139866545872431858949300420940928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2475073480686685128572376418106170725208063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK)) = N3.frac (1196626558001) 1099511627776 := root129_rdn_cert (1196626558001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F03LogDown = N3.frac (1196626558001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196626558001 : Int) * 1099511627776 = (1196626558001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK)) = q11EdgeS001G023082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F03LogUp_exact : rup (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK) = q11EdgeS001G023082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogArgument = N3.frac (3417196874006987765892609820919297795345161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3139866545872431858949300420940928800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3417196874006987765892609820919297795345161 : Int) * 1 * (3139866545872431858949300420940928800000000 : Int) = (3417196874006987765892609820919297795345161 : Int) * 98120829558513495592165638154404025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK) = N3.frac (3417196874006987765892609820919297795345161) (3139866545872431858949300420940928800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3139866545872431858949300420940928800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196626558002 : Int)-1) * 3139866545872431858949300420940928800000000 < (3417196874006987765892609820919297795345161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664793065185746730376924002834758074791935 rfl
  have hInt18 : (3417196874006987765892609820919297795345161 : Int) * 1099511627776 ≤ (1196626558002 : Int) * 3139866545872431858949300420940928800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2475073480686685128572376418106170725208064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK)) = N3.frac (1196626558002) 1099511627776 := root129_rup_cert (1196626558002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082F03LogUp = N3.frac (598313279001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196626558002 : Int) * 549755813888 = (598313279001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082F03LogArgument / pow2z q11EdgeS001G023082F03LogK)) = q11EdgeS001G023082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082F03LogY_exact : logCoordinate q11EdgeS001G023082F03LogDown = q11EdgeS001G023082F03LogY := by
  have hBridge1 : q11EdgeS001G023082F03LogDown = N3.frac (1196626558001) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196626558001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97114930225 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082F03LogDown - (1 : Rat)) = N3.frac (97114930225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196626558001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296138185777 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082F03LogDown + (1 : Rat)) = N3.frac (2296138185777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97114930225 : Int) * 1099511627776 * (2296138185777 : Int) = (97114930225 : Int) * 1099511627776 * (2296138185777 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082F03LogDown - (1 : Rat)) / (q11EdgeS001G023082F03LogDown + (1 : Rat))) = N3.frac (97114930225) (2296138185777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082F03LogDown = ((q11EdgeS001G023082F03LogDown - (1 : Rat)) / (q11EdgeS001G023082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082F03LogDown = N3.frac (97114930225) (2296138185777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt23 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97114930225 : Int) * 2296138185777 = (97114930225 : Int) * 2296138185777 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082F03LogDown = q11EdgeS001G023082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082F03LogH0 : Rat := ((104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116 : Rat) / 104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991)
def q11EdgeS001G023082F03LogH1 : Rat := ((6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893 : Rat) / 19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679)
def q11EdgeS001G023082F03LogH2 : Rat := ((3766282893626005710844749762449757990510199223306302810986602568308982534176 : Rat) / 18807349779839915190019413277599009050920194937527157367114416759052073967755)
def q11EdgeS001G023082F03LogH3 : Rat := ((102062975877081482991982905873522016866320475829117 : Rat) / 713446735378532424568920905849410870579471714886319)
def q11EdgeS001G023082F03LogH4 : Rat := ((2151097705076654895666172 : Rat) / 19331585416672074205343673)
def q11EdgeS001G023082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F03LogP1 : Rat := ((9431309672606618550625 : Rat) / 5272250568183292965093729)
def q11EdgeS001G023082F03LogP2 : Rat := ((88949602140603162391816354355962375687890625 : Rat) / 27796626053709055502685230098028994957641755125441)
def q11EdgeS001G023082F03LogP3 : Rat := ((838911243043180988108927324318582429933885806507444948301025390625 : Rat) / 146550777505246092389761661903368901695482038474237589873618831888717459489)
def q11EdgeS001G023082F03LogP4 : Rat := ((7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625 : Rat) / 772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481)
def q11EdgeS001G023082F03LogP5 : Rat := ((74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625 : Rat) / 4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649)
def q11EdgeS001G023082F03LogP6 : Rat := ((703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625 : Rat) / 21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121)
theorem q11EdgeS001G023082F03LogH6_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 6 0 = q11EdgeS001G023082F03LogH6 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082F03LogH5_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 5 1 = q11EdgeS001G023082F03LogH5 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9431309672606618550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5272250568183292965093729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH6)) = q11EdgeS001G023082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 5 0 q11EdgeS001G023082F03LogH6 q11EdgeS001G023082F03LogH5 q11EdgeS001G023082F03LogH6_exact hBridge32
theorem q11EdgeS001G023082F03LogH4_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 4 2 = q11EdgeS001G023082F03LogH4 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH4 = N3.frac (2151097705076654895666172) (19331585416672074205343673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57994756250016222616031019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9431309672606618550625 : Int) * (1 : Int) * (57994756250016222616031019 : Int) = (9431309672606618550625 : Int) * 5272250568183292965093729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH5) = N3.frac (9431309672606618550625) (57994756250016222616031019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57994756250016222616031019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19331585416672074205343673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57994756250016222616031019 + (9431309672606618550625 : Int) * 9) * (19331585416672074205343673 : Int) = (2151097705076654895666172 : Int) * 9 * 57994756250016222616031019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH5)) = N3.frac (2151097705076654895666172) (19331585416672074205343673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19331585416672074205343673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19331585416672074205343673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2151097705076654895666172 : Int) * 19331585416672074205343673 = (2151097705076654895666172 : Int) * 19331585416672074205343673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH5)) = q11EdgeS001G023082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 4 1 q11EdgeS001G023082F03LogH5 q11EdgeS001G023082F03LogH4 q11EdgeS001G023082F03LogH5_exact hBridge32
theorem q11EdgeS001G023082F03LogH3_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 3 3 = q11EdgeS001G023082F03LogH3 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH3 = N3.frac (102062975877081482991982905873522016866320475829117) (713446735378532424568920905849410870579471714886319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F03LogH4 = N3.frac (2151097705076654895666172) (19331585416672074205343673) := rfl
  have hInt19 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19331585416672074205343673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101920962196933203509845843692772981511353102126617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9431309672606618550625 : Int) * (2151097705076654895666172 : Int) * (101920962196933203509845843692772981511353102126617 : Int) = (20287668592611354591008882964147907852481957500 : Int) * 5272250568183292965093729 * 19331585416672074205343673 := rfl
  have hBridge23 : ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH4) = N3.frac (20287668592611354591008882964147907852481957500) (101920962196933203509845843692772981511353102126617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101920962196933203509845843692772981511353102126617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (713446735378532424568920905849410870579471714886319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101920962196933203509845843692772981511353102126617 + (20287668592611354591008882964147907852481957500 : Int) * 7) * (713446735378532424568920905849410870579471714886319 : Int) = (102062975877081482991982905873522016866320475829117 : Int) * 7 * 101920962196933203509845843692772981511353102126617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH4)) = N3.frac (102062975877081482991982905873522016866320475829117) (713446735378532424568920905849410870579471714886319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (713446735378532424568920905849410870579471714886319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (713446735378532424568920905849410870579471714886319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102062975877081482991982905873522016866320475829117 : Int) * 713446735378532424568920905849410870579471714886319 = (102062975877081482991982905873522016866320475829117 : Int) * 713446735378532424568920905849410870579471714886319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH4)) = q11EdgeS001G023082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 3 2 q11EdgeS001G023082F03LogH4 q11EdgeS001G023082F03LogH3 q11EdgeS001G023082F03LogH4_exact hBridge32
theorem q11EdgeS001G023082F03LogH2_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 2 4 = q11EdgeS001G023082F03LogH2 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH2 = N3.frac (3766282893626005710844749762449757990510199223306302810986602568308982534176) (18807349779839915190019413277599009050920194937527157367114416759052073967755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F03LogH3 = N3.frac (102062975877081482991982905873522016866320475829117) (713446735378532424568920905849410870579471714886319) := rfl
  have hInt19 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (713446735378532424568920905849410870579471714886319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3761469955967983038003882655519801810184038987505431473422883351810414793551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9431309672606618550625 : Int) * (102062975877081482991982905873522016866320475829117 : Int) * (3761469955967983038003882655519801810184038987505431473422883351810414793551 : Int) = (962587531604534568173421385991236065232047160174267512743843299713548125 : Int) * 5272250568183292965093729 * 713446735378532424568920905849410870579471714886319 := rfl
  have hBridge23 : ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH3) = N3.frac (962587531604534568173421385991236065232047160174267512743843299713548125) (3761469955967983038003882655519801810184038987505431473422883351810414793551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3761469955967983038003882655519801810184038987505431473422883351810414793551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18807349779839915190019413277599009050920194937527157367114416759052073967755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3761469955967983038003882655519801810184038987505431473422883351810414793551 + (962587531604534568173421385991236065232047160174267512743843299713548125 : Int) * 5) * (18807349779839915190019413277599009050920194937527157367114416759052073967755 : Int) = (3766282893626005710844749762449757990510199223306302810986602568308982534176 : Int) * 5 * 3761469955967983038003882655519801810184038987505431473422883351810414793551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH3)) = N3.frac (3766282893626005710844749762449757990510199223306302810986602568308982534176) (18807349779839915190019413277599009050920194937527157367114416759052073967755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18807349779839915190019413277599009050920194937527157367114416759052073967755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18807349779839915190019413277599009050920194937527157367114416759052073967755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3766282893626005710844749762449757990510199223306302810986602568308982534176 : Int) * 18807349779839915190019413277599009050920194937527157367114416759052073967755 = (3766282893626005710844749762449757990510199223306302810986602568308982534176 : Int) * 18807349779839915190019413277599009050920194937527157367114416759052073967755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH3)) = q11EdgeS001G023082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 2 3 q11EdgeS001G023082F03LogH3 q11EdgeS001G023082F03LogH2 q11EdgeS001G023082F03LogH3_exact hBridge32
theorem q11EdgeS001G023082F03LogH1_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 1 5 = q11EdgeS001G023082F03LogH1 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH1 = N3.frac (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893) (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F03LogH2 = N3.frac (3766282893626005710844749762449757990510199223306302810986602568308982534176) (18807349779839915190019413277599009050920194937527157367114416759052073967755) := rfl
  have hInt19 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18807349779839915190019413277599009050920194937527157367114416759052073967755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9431309672606618550625 : Int) * (3766282893626005710844749762449757990510199223306302810986602568308982534176 : Int) * (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) = (7104196056885558376318492472026543979049242278200186215388160559308120767066735378464456929732000 : Int) * 5272250568183292965093729 * 18807349779839915190019413277599009050920194937527157367114416759052073967755 := rfl
  have hBridge23 : ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH2) = N3.frac (7104196056885558376318492472026543979049242278200186215388160559308120767066735378464456929732000) (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 + (7104196056885558376318492472026543979049242278200186215388160559308120767066735378464456929732000 : Int) * 3) * (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) = (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893 : Int) * 3 * 19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH2)) = N3.frac (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893) (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893 : Int) * 19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 = (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893 : Int) * 19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH2)) = q11EdgeS001G023082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 1 4 q11EdgeS001G023082F03LogH2 q11EdgeS001G023082F03LogH1 q11EdgeS001G023082F03LogH2_exact hBridge32
theorem q11EdgeS001G023082F03LogH0_exact : hsum (q11EdgeS001G023082F03LogY ^ 2) 0 6 = q11EdgeS001G023082F03LogH0 := by
  have hBridge1 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt2 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge6 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge8 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082F03LogH0 = N3.frac (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116) (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082F03LogH1 = N3.frac (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893) (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679) := rfl
  have hInt19 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9431309672606618550625 : Int) * (6617574900242413739466547089264688492179579823554823917682415472028674386963661724058352469229645893 : Int) * (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) = (62412398165855055540293965667212287100323425380906757596881417385838073389800163215707691605021708167595454797893643833125 : Int) * 5272250568183292965093729 * 19831412112556584543270685790377985844601591743829871194401081934408098798589784966039664036899741679 := rfl
  have hBridge23 : ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH1) = N3.frac (62412398165855055540293965667212287100323425380906757596881417385838073389800163215707691605021708167595454797893643833125) (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 + (62412398165855055540293965667212287100323425380906757596881417385838073389800163215707691605021708167595454797893643833125 : Int) * 1) * (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) = (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116 : Int) * 1 * 104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH1)) = N3.frac (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116) (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116 : Int) * 104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 = (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116 : Int) * 104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082F03LogY ^ 2) * q11EdgeS001G023082F03LogH1)) = q11EdgeS001G023082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 0 5 q11EdgeS001G023082F03LogH1 q11EdgeS001G023082F03LogH0 q11EdgeS001G023082F03LogH1_exact hBridge32
theorem q11EdgeS001G023082F03LogP0_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F03LogP0 := by
  have hBridge1 : q11EdgeS001G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082F03LogP1_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F03LogP1 := by
  have hBridge1 : q11EdgeS001G023082F03LogP1 = N3.frac (9431309672606618550625) (5272250568183292965093729) := rfl
  have hBridge2 : q11EdgeS001G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt4 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge8 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge10 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9431309672606618550625 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 1 * 5272250568183292965093729 := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogP0 * (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9431309672606618550625 : Int) * 5272250568183292965093729 = (9431309672606618550625 : Int) * 5272250568183292965093729 := rfl
  have hBridge19 : (q11EdgeS001G023082F03LogP0 * (q11EdgeS001G023082F03LogY ^ 2)) = q11EdgeS001G023082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 0 q11EdgeS001G023082F03LogP0 q11EdgeS001G023082F03LogP1 q11EdgeS001G023082F03LogP0_exact hBridge19
theorem q11EdgeS001G023082F03LogP2_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F03LogP2 := by
  have hBridge1 : q11EdgeS001G023082F03LogP2 = N3.frac (88949602140603162391816354355962375687890625) (27796626053709055502685230098028994957641755125441) := rfl
  have hBridge2 : q11EdgeS001G023082F03LogP1 = N3.frac (9431309672606618550625) (5272250568183292965093729) := rfl
  have hBridge3 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt4 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge8 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge10 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge9.trans hBridge8
  have hInt11 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27796626053709055502685230098028994957641755125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9431309672606618550625 : Int) * (9431309672606618550625 : Int) * (27796626053709055502685230098028994957641755125441 : Int) = (88949602140603162391816354355962375687890625 : Int) * 5272250568183292965093729 * 5272250568183292965093729 := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogP1 * (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (88949602140603162391816354355962375687890625) (27796626053709055502685230098028994957641755125441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27796626053709055502685230098028994957641755125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27796626053709055502685230098028994957641755125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88949602140603162391816354355962375687890625 : Int) * 27796626053709055502685230098028994957641755125441 = (88949602140603162391816354355962375687890625 : Int) * 27796626053709055502685230098028994957641755125441 := rfl
  have hBridge19 : (q11EdgeS001G023082F03LogP1 * (q11EdgeS001G023082F03LogY ^ 2)) = q11EdgeS001G023082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 1 q11EdgeS001G023082F03LogP1 q11EdgeS001G023082F03LogP2 q11EdgeS001G023082F03LogP1_exact hBridge19
theorem q11EdgeS001G023082F03LogP3_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F03LogP3 := by
  have hBridge1 : q11EdgeS001G023082F03LogP3 = N3.frac (838911243043180988108927324318582429933885806507444948301025390625) (146550777505246092389761661903368901695482038474237589873618831888717459489) := rfl
  have hBridge2 : q11EdgeS001G023082F03LogP2 = N3.frac (88949602140603162391816354355962375687890625) (27796626053709055502685230098028994957641755125441) := rfl
  have hBridge3 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt4 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge8 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge10 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge9.trans hBridge8
  have hInt11 : (27796626053709055502685230098028994957641755125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146550777505246092389761661903368901695482038474237589873618831888717459489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88949602140603162391816354355962375687890625 : Int) * (9431309672606618550625 : Int) * (146550777505246092389761661903368901695482038474237589873618831888717459489 : Int) = (838911243043180988108927324318582429933885806507444948301025390625 : Int) * 27796626053709055502685230098028994957641755125441 * 5272250568183292965093729 := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogP2 * (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (838911243043180988108927324318582429933885806507444948301025390625) (146550777505246092389761661903368901695482038474237589873618831888717459489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146550777505246092389761661903368901695482038474237589873618831888717459489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146550777505246092389761661903368901695482038474237589873618831888717459489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (838911243043180988108927324318582429933885806507444948301025390625 : Int) * 146550777505246092389761661903368901695482038474237589873618831888717459489 = (838911243043180988108927324318582429933885806507444948301025390625 : Int) * 146550777505246092389761661903368901695482038474237589873618831888717459489 := rfl
  have hBridge19 : (q11EdgeS001G023082F03LogP2 * (q11EdgeS001G023082F03LogY ^ 2)) = q11EdgeS001G023082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 2 q11EdgeS001G023082F03LogP2 q11EdgeS001G023082F03LogP3 q11EdgeS001G023082F03LogP2_exact hBridge19
theorem q11EdgeS001G023082F03LogP4_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F03LogP4 := by
  have hBridge1 : q11EdgeS001G023082F03LogP4 = N3.frac (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625) (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481) := rfl
  have hBridge2 : q11EdgeS001G023082F03LogP3 = N3.frac (838911243043180988108927324318582429933885806507444948301025390625) (146550777505246092389761661903368901695482038474237589873618831888717459489) := rfl
  have hBridge3 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt4 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge8 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge10 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge9.trans hBridge8
  have hInt11 : (146550777505246092389761661903368901695482038474237589873618831888717459489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838911243043180988108927324318582429933885806507444948301025390625 : Int) * (9431309672606618550625 : Int) * (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 : Int) = (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625 : Int) * 146550777505246092389761661903368901695482038474237589873618831888717459489 * 5272250568183292965093729 := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogP3 * (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625) (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625 : Int) * 772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 = (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625 : Int) * 772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 := rfl
  have hBridge19 : (q11EdgeS001G023082F03LogP3 * (q11EdgeS001G023082F03LogY ^ 2)) = q11EdgeS001G023082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 3 q11EdgeS001G023082F03LogP3 q11EdgeS001G023082F03LogP4 q11EdgeS001G023082F03LogP3_exact hBridge19
theorem q11EdgeS001G023082F03LogP5_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F03LogP5 := by
  have hBridge1 : q11EdgeS001G023082F03LogP5 = N3.frac (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625) (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649) := rfl
  have hBridge2 : q11EdgeS001G023082F03LogP4 = N3.frac (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625) (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481) := rfl
  have hBridge3 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt4 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge8 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge10 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge9.trans hBridge8
  have hInt11 : (772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7912031720971594689156114828687120133866317316858270503436806181929486703662261962890625 : Int) * (9431309672606618550625 : Int) * (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 : Int) = (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625 : Int) * 772652419969737060127429316508233214724737340668696280301340854587328524620381232443103793645444481 * 5272250568183292965093729 := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogP4 * (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625) (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625 : Int) * 4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 = (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625 : Int) * 4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 := rfl
  have hBridge19 : (q11EdgeS001G023082F03LogP4 * (q11EdgeS001G023082F03LogY ^ 2)) = q11EdgeS001G023082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 4 q11EdgeS001G023082F03LogP4 q11EdgeS001G023082F03LogP5 q11EdgeS001G023082F03LogP4_exact hBridge19
theorem q11EdgeS001G023082F03LogP6_exact : (q11EdgeS001G023082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F03LogP6 := by
  have hBridge1 : q11EdgeS001G023082F03LogP6 = N3.frac (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625) (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121) := rfl
  have hBridge2 : q11EdgeS001G023082F03LogP5 = N3.frac (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625) (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649) := rfl
  have hBridge3 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hInt4 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge8 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge10 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge9.trans hBridge8
  have hInt11 : (4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74620821299969791444176712488870288962093584252717736640514762315759984017606394362133866872062778472900390625 : Int) * (9431309672606618550625 : Int) * (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 : Int) = (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625 : Int) * 4073617160193642511110587621032867625168363743236722420638546861864088311901716610791054894539143856240396561139970030759649 * 5272250568183292965093729 := rfl
  have hBridge15 : (q11EdgeS001G023082F03LogP5 * (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625) (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625 : Int) * 21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 = (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625 : Int) * 21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 := rfl
  have hBridge19 : (q11EdgeS001G023082F03LogP5 * (q11EdgeS001G023082F03LogY ^ 2)) = q11EdgeS001G023082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03LogY ^ 2) 5 q11EdgeS001G023082F03LogP5 q11EdgeS001G023082F03LogP6 q11EdgeS001G023082F03LogP5_exact hBridge19
def q11EdgeS001G023082F03LogPositive : QI := ⟨((3903679906753 : Rat) / 1099511627776), ((3903679906755 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082F03LogPositive_exact : logPos q11EdgeS001G023082F03LogArgument q11EdgeS001G023082F03LogK = q11EdgeS001G023082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082F03LogArgument q11EdgeS001G023082F03LogK q11EdgeS001G023082F03LogDown q11EdgeS001G023082F03LogUp q11EdgeS001G023082F03LogY q11EdgeS001G023082F03LogH0 q11EdgeS001G023082F03LogP6 q11EdgeS001G023082F03LogPositive
    q11EdgeS001G023082F03LogDown_exact q11EdgeS001G023082F03LogUp_exact q11EdgeS001G023082F03LogY_exact q11EdgeS001G023082F03LogH0_exact q11EdgeS001G023082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03LogDown = N3.frac (1196626558001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082F03LogUp = N3.frac (598313279001) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082F03LogY = N3.frac (97114930225) (2296138185777) := rfl
  have hBridge7 : q11EdgeS001G023082F03LogH0 = N3.frac (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116) (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991) := rfl
  have hBridge8 : q11EdgeS001G023082F03LogP6 = N3.frac (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625) (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196626558001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196626558000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296138185777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296138185776 rfl
  have hInt15 : (0 : Int) * 2296138185777 ≤ (97114930225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97114930225 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G023082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97114930225 : Int) * (104618586176469346174045376238844147999754992835123448887319584205230771412200526506852783318109714018337773857390457766664116 : Int) * (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) = (10160026696765970090543787419419222367645779446278388667953395307366998445718778845421271036285268855785577278642303406590394956351306100 : Int) * 2296138185777 * 104556173778303491118505082273176935712654669409742542129722702787844933338810726343637075626504692310170178402592564122830991 := rfl
  have hBridge21 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0) = N3.frac (10160026696765970090543787419419222367645779446278388667953395307366998445718778845421271036285268855785577278642303406590394956351306100) (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10160026696765970090543787419419222367645779446278388667953395307366998445718778845421271036285268855785577278642303406590394956351306100 : Int) * (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) = (20320053393531940181087574838838444735291558892556777335906790614733996891437557690842542072570537711571154557284606813180789912702612200 : Int) * 1 * 240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) = N3.frac (20320053393531940181087574838838444735291558892556777335906790614733996891437557690842542072570537711571154557284606813180789912702612200) (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49314459203402674918508576657461266397269568238437257619564578422167965725515526794353367167087745256020140391553175240485442482751290067124180674835667527036017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97114930225 : Int) * (703772073704255081818721479815595551568003893665613827508630622005507777065719295536772964618935886906816268975381910800933837890625 : Int) * (49314459203402674918508576657461266397269568238437257619564578422167965725515526794353367167087745256020140391553175240485442482751290067124180674835667527036017 : Int) = (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * 2296138185777 * 21477130387392144087140330668623600050338011777511823605005676729808208344592531093944143656621060737607817884197549175144241927958797518582356141121 := rfl
  have hBridge31 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) = N3.frac (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625) (49314459203402674918508576657461266397269568238437257619564578422167965725515526794353367167087745256020140391553175240485442482751290067124180674835667527036017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296138185777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97114930225 : Int) * (97114930225 : Int) * (5272250568183292965093729 : Int) = (9431309672606618550625 : Int) * 2296138185777 * 2296138185777 := rfl
  have hBridge36 : (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) = N3.frac (9431309672606618550625) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G023082F03LogY ^ 2) = (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogY) := pow_two q11EdgeS001G023082F03LogY
  have hBridge38 : (q11EdgeS001G023082F03LogY ^ 2) = N3.frac (9431309672606618550625) (5272250568183292965093729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5272250568183292965093729 - (9431309672606618550625 : Int) * 1) * (5272250568183292965093729 : Int) = (5262819258510686346543104 : Int) * 1 * 5272250568183292965093729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2)) = N3.frac (5262819258510686346543104) (5272250568183292965093729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49314459203402674918508576657461266397269568238437257619564578422167965725515526794353367167087745256020140391553175240485442482751290067124180674835667527036017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5272250568183292965093729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49226242619219218740681673470228039647594143508599014943973278245246612686517053415808126398255182932803393139312286239104350243222613691553880861717224742715392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5262819258510686346543104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * 5272250568183292965093729 * (49226242619219218740681673470228039647594143508599014943973278245246612686517053415808126398255182932803393139312286239104350243222613691553880861717224742715392 : Int) = (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * 49314459203402674918508576657461266397269568238437257619564578422167965725515526794353367167087745256020140391553175240485442482751290067124180674835667527036017 * (5262819258510686346543104 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))) = N3.frac (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625) (49226242619219218740681673470228039647594143508599014943973278245246612686517053415808126398255182932803393139312286239104350243222613691553880861717224742715392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49226242619219218740681673470228039647594143508599014943973278245246612686517053415808126398255182932803393139312286239104350243222613691553880861717224742715392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * (24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 : Int) = (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * 1 * 49226242619219218740681673470228039647594143508599014943973278245246612686517053415808126398255182932803393139312286239104350243222613691553880861717224742715392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2)))) = N3.frac (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625) (24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G023082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G023082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G023082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G023082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598313279001 : Int) * 1099511627776 - (1196626558001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G023082F03LogUp - q11EdgeS001G023082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196626558001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196626558001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196626558001 : Int) = (1 : Int) * 1099511627776 * (1196626558001 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G023082F03LogUp - q11EdgeS001G023082F03LogDown) / q11EdgeS001G023082F03LogDown) = N3.frac (1) (1196626558001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20320053393531940181087574838838444735291558892556777335906790614733996891437557690842542072570537711571154557284606813180789912702612200 : Int) * 24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 - (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * 240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007) * (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) = (22915878928595425230807321223406138317351983891007426162073667741817690302767588751648726096794684455981161029235849010084787987536120027450767581191438669010725 : Int) * 240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 * 24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) = N3.frac (22915878928595425230807321223406138317351983891007426162073667741817690302767588751648726096794684455981161029235849010084787987536120027450767581191438669010725) (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G023082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22915878928595425230807321223406138317351983891007426162073667741817690302767588751648726096794684455981161029235849010084787987536120027450767581191438669010725 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656) * (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 : Int) = (91671394267851347514796569729893132080280735317980461742426660697718920770166562538374996924799241900952283451236355258636142352164203593640845938062444982264793053875313351701 : Int) * 270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogK : Rat) * L2.lo)) = N3.frac (91671394267851347514796569729893132080280735317980461742426660697718920770166562538374996924799241900952283451236355258636142352164203593640845938062444982264793053875313351701) (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20320053393531940181087574838838444735291558892556777335906790614733996891437557690842542072570537711571154557284606813180789912702612200 : Int) * 24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 + (68346775832092289556426802611000307857347087475864406340295848441363237335432184625489860380634352370703953038439046510159863531589508056640625 : Int) * 240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007) * (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) = (22915878928595426734436389529436508558741641333014199023709592210834629789276254461639947476302746216758089403191601165571754833195143250967765276160615915104475 : Int) * 240075423171098517501749692123086612277375053198993940134397476567371245364178364449466455496756229856851756403457318098307691059931015007 * 24613121309609609370340836735114019823797071754299507471986639122623306343258526707904063199127591466401696569656143119552175121611306845776940430858612371357696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) = N3.frac (22915878928595426734436389529436508558741641333014199023709592210834629789276254461639947476302746216758089403191601165571754833195143250967765276160615915104475) (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196626558001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((22915878928595426734436389529436508558741641333014199023709592210834629789276254461639947476302746216758089403191601165571754833195143250967765276160615915104475 : Int) * 1196626558001 + (1 : Int) * 270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656) * (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) = (22915878928821683065281989436924859326382522881369510478988975430688399445564463468713945231231289844682044407458266210843089107952065863129083738801142589991131 : Int) * 270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 * 1196626558001 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogUp - q11EdgeS001G023082F03LogDown) / q11EdgeS001G023082F03LogDown)) = N3.frac (22915878928821683065281989436924859326382522881369510478988975430688399445564463468713945231231289844682044407458266210843089107952065863129083738801142589991131) (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G023082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22915878928821683065281989436924859326382522881369510478988975430688399445564463468713945231231289844682044407458266210843089107952065863129083738801142589991131 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656) * (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 : Int) = (91671394267872925143488089456221719566967373674264923279523079711253197928308284251327563165426132499023916490155273365803423925626406973009979485778426064942456639890749875179 : Int) * 270744334405705703073749204086254218061767789297294582191853030348856369775843793786944695190403506130418662266217574315073926337724375303546344739444736084934656 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogUp - q11EdgeS001G023082F03LogDown) / q11EdgeS001G023082F03LogDown)) + ((q11EdgeS001G023082F03LogK : Rat) * L2.hi)) = N3.frac (91671394267872925143488089456221719566967373674264923279523079711253197928308284251327563165426132499023916490155273365803423925626406973009979485778426064942456639890749875179) (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903679906753 : Int) * 25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 ≤ (91671394267851347514796569729893132080280735317980461742426660697718920770166562538374996924799241900952283451236355258636142352164203593640845938062444982264793053875313351701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20822484708679041819566669259297274855345776442866048752485453710985122109533134745055264631029402060691910281136148972839465849576788638651998864760731085423848270832888446976 rfl
  have hInt114 : (91671394267851347514796569729893132080280735317980461742426660697718920770166562538374996924799241900952283451236355258636142352164203593640845938062444982264793053875313351701 : Int) * 1099511627776 < ((3903679906753 : Int)+1) * 25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4997707094843612053280811904324076201875425386786220819949260639606191231211245613349342683118881528711114608449114690936352625929457480231739151314854860176151729167111553023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogK : Rat) * L2.lo))) = N3.frac (3903679906753) 1099511627776 := root129_rdn_cert (3903679906753 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903679906755 : Int)-1) * 25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 < (91671394267872925143488089456221719566967373674264923279523079711253197928308284251327563165426132499023916490155273365803423925626406973009979485778426064942456639890749875179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18727146551315363209478459825326391745889918561760457411679992280333620676467884694788041480092527743570092683889460475421409035794625539696387992425871316177850063331109371903 rfl
  have hInt118 : (91671394267872925143488089456221719566967373674264923279523079711253197928308284251327563165426132499023916490155273365803423925626406973009979485778426064942456639890749875179 : Int) * 1099511627776 ≤ (3903679906755 : Int) * 25820191803522653872847481163621351057221201829652269572434714350591313340744380358404607314148283589403024889585263663775818475506246118883738016075585945600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7093045252207290663369021338294959311331283267891812160754722070257692664276495663616565834055755845832932205695803188354409439711620579187350023649714629422149936668890628096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogUp - q11EdgeS001G023082F03LogDown) / q11EdgeS001G023082F03LogDown)) + ((q11EdgeS001G023082F03LogK : Rat) * L2.hi))) = N3.frac (3903679906755) 1099511627776 := root129_rup_cert (3903679906755 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G023082F03LogPositive.lo = N3.frac (3903679906753) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G023082F03LogPositive.hi = N3.frac (3903679906755) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903679906753 : Int) * 1099511627776 = (3903679906753 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogK : Rat) * L2.lo))) = q11EdgeS001G023082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903679906755 : Int) * 1099511627776 = (3903679906755 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082F03LogY * q11EdgeS001G023082F03LogP6) / ((1 : Rat) - (q11EdgeS001G023082F03LogY ^ 2))))) + ((q11EdgeS001G023082F03LogUp - q11EdgeS001G023082F03LogDown) / q11EdgeS001G023082F03LogDown)) + ((q11EdgeS001G023082F03LogK : Rat) * L2.hi))) = q11EdgeS001G023082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G023082F03LogValue : QI := ⟨((3903679906753 : Rat) / 1099511627776), ((3903679906755 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082F03LogValue_exact : logI q11EdgeS001G023082F03LogArgument = q11EdgeS001G023082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082F03LogArgument q11EdgeS001G023082F03LogK q11EdgeS001G023082F03LogPositive q11EdgeS001G023082F03LogValue q11EdgeS001G023082F03LogK_exact q11EdgeS001G023082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03LogArgument = N3.frac (3417196874006987765892609820919297795345161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (3417196874006987765892609820919297795345161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3417196874006987765892609820919297795345160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F03LogPositive.lo = N3.frac (3903679906753) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082F03LogPositive.hi = N3.frac (3903679906755) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082F03LogValue.lo = N3.frac (3903679906753) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082F03LogValue.hi = N3.frac (3903679906755) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903679906753 : Int) * 1099511627776 = (3903679906753 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082F03LogPositive.lo = q11EdgeS001G023082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903679906755 : Int) * 1099511627776 = (3903679906755 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082F03LogPositive.hi = q11EdgeS001G023082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082F03AtanMagnitude : Rat := ((1848237043378173055869 : Rat) / 34881305762500000000)
def q11EdgeS001G023082F03AtanReduced : Rat := ((34881305762500000000 : Rat) / 1848237043378173055869)
def q11EdgeS001G023082F03AtanRatio : Rat := ((34881305762500000000 : Rat) / 1848237043378173055869)
def q11EdgeS001G023082F03AtanDown : Rat := ((2593850273 : Rat) / 137438953472)
def q11EdgeS001G023082F03AtanUp : Rat := ((20750802185 : Rat) / 1099511627776)
def q11EdgeS001G023082F03AtanIndex : Nat := 0
theorem q11EdgeS001G023082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082F03AtanArgument = q11EdgeS001G023082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082F03AtanArgument = N3.frac (1848237043378173055869) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (1848237043378173055869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848237043378173055869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082F03AtanMagnitude = N3.frac (1848237043378173055869) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1848237043378173055869 : Int) * 34881305762500000000 = (1848237043378173055869 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082F03AtanArgument = q11EdgeS001G023082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082F03AtanMagnitude = q11EdgeS001G023082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G023082F03AtanMagnitude = N3.frac (1848237043378173055869) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (1848237043378173055869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813355737615673055868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (1848237043378173055869 : Int) = (34881305762500000000 : Int) * 1 * (1848237043378173055869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082F03AtanMagnitude) = N3.frac (34881305762500000000) (1848237043378173055869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082F03AtanReduced = N3.frac (34881305762500000000) (1848237043378173055869) := rfl
  have hInt14 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 1848237043378173055869 = (34881305762500000000 : Int) * 1848237043378173055869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082F03AtanMagnitude) = q11EdgeS001G023082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082F03AtanIndex_exact : atIdx q11EdgeS001G023082F03AtanReduced = q11EdgeS001G023082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G023082F03AtanReduced = N3.frac (34881305762500000000) (1848237043378173055869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1848237043378173055869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848237043378173055868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 1848237043378173055869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569186597278173055868 rfl
  have hBridge13 : q11EdgeS001G023082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082F03AtanIndex]
theorem q11EdgeS001G023082F03AtanRatio_exact : (q11EdgeS001G023082F03AtanReduced - (q11EdgeS001G023082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082F03AtanReduced * ((q11EdgeS001G023082F03AtanIndex : Rat) / 4)) = q11EdgeS001G023082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G023082F03AtanReduced = N3.frac (34881305762500000000) (1848237043378173055869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 1848237043378173055869) * (1848237043378173055869 : Int) = (34881305762500000000 : Int) * 1848237043378173055869 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082F03AtanReduced - ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (1848237043378173055869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1848237043378173055869 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082F03AtanReduced * ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082F03AtanReduced * ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (1848237043378173055869 : Int) = (34881305762500000000 : Int) * 1848237043378173055869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F03AtanReduced - ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F03AtanReduced * ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (1848237043378173055869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082F03AtanRatio = N3.frac (34881305762500000000) (1848237043378173055869) := rfl
  have hInt35 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1848237043378173055869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 1848237043378173055869 = (34881305762500000000 : Int) * 1848237043378173055869 := rfl
  have hBridge38 : ((q11EdgeS001G023082F03AtanReduced - ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082F03AtanReduced * ((q11EdgeS001G023082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082F03AtanDown_exact : rdn q11EdgeS001G023082F03AtanRatio = q11EdgeS001G023082F03AtanDown := by
  have hBridge1 : q11EdgeS001G023082F03AtanRatio = N3.frac (34881305762500000000) (1848237043378173055869) := rfl
  have hInt2 : 0 < (1848237043378173055869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20750802184 : Int) * 1848237043378173055869 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1597247673543600782104 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((20750802184 : Int)+1) * 1848237043378173055869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250989369834572273764 rfl
  have hBridge5 : (rdn q11EdgeS001G023082F03AtanRatio) = N3.frac (20750802184) 1099511627776 := root129_rdn_cert (20750802184 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20750802184 : Int) * 137438953472 = (2593850273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082F03AtanRatio) = q11EdgeS001G023082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082F03AtanUp_exact : rup q11EdgeS001G023082F03AtanRatio = q11EdgeS001G023082F03AtanUp := by
  have hBridge1 : q11EdgeS001G023082F03AtanRatio = N3.frac (34881305762500000000) (1848237043378173055869) := rfl
  have hInt2 : 0 < (1848237043378173055869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20750802185 : Int)-1) * 1848237043378173055869 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1597247673543600782103 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (20750802185 : Int) * 1848237043378173055869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250989369834572273765 rfl
  have hBridge5 : (rup q11EdgeS001G023082F03AtanRatio) = N3.frac (20750802185) 1099511627776 := root129_rup_cert (20750802185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082F03AtanUp = N3.frac (20750802185) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20750802185 : Int) * 1099511627776 = (20750802185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082F03AtanRatio) = q11EdgeS001G023082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082F03AtanH0 : Rat := ((1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931 : Rat) / (495 * 2 ^ 370))
def q11EdgeS001G023082F03AtanH1 : Rat := ((21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981 : Rat) / (495 * 2 ^ 296))
def q11EdgeS001G023082F03AtanH2 : Rat := ((667088966652675922508915898478797355864647750113958933615784692433171 : Rat) / (495 * 2 ^ 222))
def q11EdgeS001G023082F03AtanH3 : Rat := ((35314597358955027986052313513559233122334456255 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G023082F03AtanH4 : Rat := ((207723572713115709831863 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G023082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082F03AtanP1 : Rat := ((6728059238742174529 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G023082F03AtanP2 : Rat := ((45266781120023929036644320835496371841 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G023082F03AtanP3 : Rat := ((304557584922696834493151115318998165436932523410303037889 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G023082F03AtanP4 : Rat := ((2049081472968154835328382433701734306610708318698360093215373599474537729281 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G023082F03AtanP5 : Rat := ((13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G023082F03AtanP6 : Rat := ((92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G023082F03AtanH6_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 6 0 = q11EdgeS001G023082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082F03AtanH5_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 5 1 = q11EdgeS001G023082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6728059238742174529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH6)) = q11EdgeS001G023082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F03AtanDown ^ 2) 5 0 q11EdgeS001G023082F03AtanH6 q11EdgeS001G023082F03AtanH5 q11EdgeS001G023082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e78c086f26d3ec0 : q11EdgeS001G023082F03AtanH4 = N3.frac (207723572713115709831863) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanH4_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 4 2 = q11EdgeS001G023082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH4 = N3.frac (207723572713115709831863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e78c086f26d3ec0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6728059238742174529 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-6728059238742174529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH5) = N3.frac (-6728059238742174529) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-6728059238742174529 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207723572713115709831863 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH5)) = N3.frac (207723572713115709831863) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207723572713115709831863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207723572713115709831863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH5)) = q11EdgeS001G023082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F03AtanDown ^ 2) 4 1 q11EdgeS001G023082F03AtanH5 q11EdgeS001G023082F03AtanH4 q11EdgeS001G023082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ef1671d76c400e2 : q11EdgeS001G023082F03AtanH3 = N3.frac (35314597358955027986052313513559233122334456255) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanH3_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 3 3 = q11EdgeS001G023082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH3 = N3.frac (35314597358955027986052313513559233122334456255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9ef1671d76c400e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F03AtanH4 = N3.frac (207723572713115709831863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e78c086f26d3ec0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6728059238742174529 : Int) * (207723572713115709831863 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-1397576502497010020037747187967357591217527 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH4) = N3.frac (-1397576502497010020037747187967357591217527) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-1397576502497010020037747187967357591217527 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35314597358955027986052313513559233122334456255 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH4)) = N3.frac (35314597358955027986052313513559233122334456255) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35314597358955027986052313513559233122334456255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35314597358955027986052313513559233122334456255 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH4)) = q11EdgeS001G023082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F03AtanDown ^ 2) 3 2 q11EdgeS001G023082F03AtanH4 q11EdgeS001G023082F03AtanH3 q11EdgeS001G023082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c21a28fa2a3fd17 : q11EdgeS001G023082F03AtanH2 = N3.frac (667088966652675922508915898478797355864647750113958933615784692433171) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanH2_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 2 4 = q11EdgeS001G023082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH2 = N3.frac (667088966652675922508915898478797355864647750113958933615784692433171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4c21a28fa2a3fd17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F03AtanH3 = N3.frac (35314597358955027986052313513559233122334456255) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9ef1671d76c400e2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6728059238742174529 : Int) * (35314597358955027986052313513559233122334456255 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-33942671860482481818544984987700661574314868784047058305932246985 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH3) = N3.frac (-33942671860482481818544984987700661574314868784047058305932246985) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-33942671860482481818544984987700661574314868784047058305932246985 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667088966652675922508915898478797355864647750113958933615784692433171 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH3)) = N3.frac (667088966652675922508915898478797355864647750113958933615784692433171) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667088966652675922508915898478797355864647750113958933615784692433171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667088966652675922508915898478797355864647750113958933615784692433171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH3)) = q11EdgeS001G023082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F03AtanDown ^ 2) 2 3 q11EdgeS001G023082F03AtanH3 q11EdgeS001G023082F03AtanH2 q11EdgeS001G023082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_76017424b00e3fe1 : q11EdgeS001G023082F03AtanH1 = N3.frac (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanH1_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 1 5 = q11EdgeS001G023082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH1 = N3.frac (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_76017424b00e3fe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F03AtanH2 = N3.frac (667088966652675922508915898478797355864647750113958933615784692433171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4c21a28fa2a3fd17
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6728059238742174529 : Int) * (667088966652675922508915898478797355864647750113958933615784692433171 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-4488214085150506617482830207503037852509230016845427287758046110425622115255696550901459 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH2) = N3.frac (-4488214085150506617482830207503037852509230016845427287758046110425622115255696550901459) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-4488214085150506617482830207503037852509230016845427287758046110425622115255696550901459 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH2)) = N3.frac (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH2)) = q11EdgeS001G023082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F03AtanDown ^ 2) 1 4 q11EdgeS001G023082F03AtanH2 q11EdgeS001G023082F03AtanH1 q11EdgeS001G023082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f92b6f1c22c6a13 : q11EdgeS001G023082F03AtanH0 = N3.frac (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanH0_exact : hsum (-q11EdgeS001G023082F03AtanDown ^ 2) 0 6 = q11EdgeS001G023082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge8 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (-6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082F03AtanH0 = N3.frac (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0f92b6f1c22c6a13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082F03AtanH1 = N3.frac (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_76017424b00e3fe1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6728059238742174529 : Int) * (21002445291864237258025863331514209247990758579663122157397440337856631531694154085965383981 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-141305696082104267668022307249439228647094185305965213404214525168506060044931289565236505222389050844402819949 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH1) = N3.frac (-141305696082104267668022307249439228647094185305965213404214525168506060044931289565236505222389050844402819949) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-141305696082104267668022307249439228647094185305965213404214525168506060044931289565236505222389050844402819949 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH1)) = N3.frac (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082F03AtanDown ^ 2)) * q11EdgeS001G023082F03AtanH1)) = q11EdgeS001G023082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082F03AtanDown ^ 2) 0 5 q11EdgeS001G023082F03AtanH1 q11EdgeS001G023082F03AtanH0 q11EdgeS001G023082F03AtanH1_exact hBridge33
theorem q11EdgeS001G023082F03AtanP0_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_399b612dc6ff4848 : q11EdgeS001G023082F03AtanP1 = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanP1_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP1 = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_399b612dc6ff4848
  have hBridge2 : q11EdgeS001G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge10 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6728059238742174529 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03AtanP0 * (q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6728059238742174529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (6728059238742174529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F03AtanP0 * (q11EdgeS001G023082F03AtanDown ^ 2)) = q11EdgeS001G023082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03AtanDown ^ 2) 0 q11EdgeS001G023082F03AtanP0 q11EdgeS001G023082F03AtanP1 q11EdgeS001G023082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_01987c71b0924564 : q11EdgeS001G023082F03AtanP2 = N3.frac (45266781120023929036644320835496371841) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanP2_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP2 = N3.frac (45266781120023929036644320835496371841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_01987c71b0924564
  have hBridge2 : q11EdgeS001G023082F03AtanP1 = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_399b612dc6ff4848
  have hBridge3 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge10 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6728059238742174529 : Int) * (6728059238742174529 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (45266781120023929036644320835496371841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03AtanP1 * (q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (45266781120023929036644320835496371841) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45266781120023929036644320835496371841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (45266781120023929036644320835496371841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F03AtanP1 * (q11EdgeS001G023082F03AtanDown ^ 2)) = q11EdgeS001G023082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03AtanDown ^ 2) 1 q11EdgeS001G023082F03AtanP1 q11EdgeS001G023082F03AtanP2 q11EdgeS001G023082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_77586d7eaead2a0b : q11EdgeS001G023082F03AtanP3 = N3.frac (304557584922696834493151115318998165436932523410303037889) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanP3_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP3 = N3.frac (304557584922696834493151115318998165436932523410303037889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_77586d7eaead2a0b
  have hBridge2 : q11EdgeS001G023082F03AtanP2 = N3.frac (45266781120023929036644320835496371841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_01987c71b0924564
  have hBridge3 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge10 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45266781120023929036644320835496371841 : Int) * (6728059238742174529 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (304557584922696834493151115318998165436932523410303037889 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03AtanP2 * (q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (304557584922696834493151115318998165436932523410303037889) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304557584922696834493151115318998165436932523410303037889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (304557584922696834493151115318998165436932523410303037889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F03AtanP2 * (q11EdgeS001G023082F03AtanDown ^ 2)) = q11EdgeS001G023082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03AtanDown ^ 2) 2 q11EdgeS001G023082F03AtanP2 q11EdgeS001G023082F03AtanP3 q11EdgeS001G023082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2649e8e86060626f : q11EdgeS001G023082F03AtanP4 = N3.frac (2049081472968154835328382433701734306610708318698360093215373599474537729281) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanP4_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP4 = N3.frac (2049081472968154835328382433701734306610708318698360093215373599474537729281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2649e8e86060626f
  have hBridge2 : q11EdgeS001G023082F03AtanP3 = N3.frac (304557584922696834493151115318998165436932523410303037889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_77586d7eaead2a0b
  have hBridge3 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge10 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304557584922696834493151115318998165436932523410303037889 : Int) * (6728059238742174529 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2049081472968154835328382433701734306610708318698360093215373599474537729281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03AtanP3 * (q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (2049081472968154835328382433701734306610708318698360093215373599474537729281) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2049081472968154835328382433701734306610708318698360093215373599474537729281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2049081472968154835328382433701734306610708318698360093215373599474537729281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F03AtanP3 * (q11EdgeS001G023082F03AtanDown ^ 2)) = q11EdgeS001G023082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03AtanDown ^ 2) 3 q11EdgeS001G023082F03AtanP3 q11EdgeS001G023082F03AtanP4 q11EdgeS001G023082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e279817e909f6be1 : q11EdgeS001G023082F03AtanP5 = N3.frac (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanP5_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP5 = N3.frac (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e279817e909f6be1
  have hBridge2 : q11EdgeS001G023082F03AtanP4 = N3.frac (2049081472968154835328382433701734306610708318698360093215373599474537729281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2649e8e86060626f
  have hBridge3 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge10 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2049081472968154835328382433701734306610708318698360093215373599474537729281 : Int) * (6728059238742174529 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03AtanP4 * (q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F03AtanP4 * (q11EdgeS001G023082F03AtanDown ^ 2)) = q11EdgeS001G023082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03AtanDown ^ 2) 4 q11EdgeS001G023082F03AtanP4 q11EdgeS001G023082F03AtanP5 q11EdgeS001G023082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9515587e3d67944b : q11EdgeS001G023082F03AtanP6 = N3.frac (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanP6_exact : (q11EdgeS001G023082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G023082F03AtanP6 = N3.frac (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9515587e3d67944b
  have hBridge2 : q11EdgeS001G023082F03AtanP5 = N3.frac (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e279817e909f6be1
  have hBridge3 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2593850273 : Int) * (2593850273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (6728059238742174529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082F03AtanDown ^ 2) = (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanDown) := pow_two q11EdgeS001G023082F03AtanDown
  have hBridge10 : (q11EdgeS001G023082F03AtanDown ^ 2) = N3.frac (6728059238742174529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13786341535138817496728258743572790831278158958833893793394572764820491512017624834599855683649 : Int) * (6728059238742174529 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082F03AtanP5 * (q11EdgeS001G023082F03AtanDown ^ 2)) = N3.frac (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082F03AtanP5 * (q11EdgeS001G023082F03AtanDown ^ 2)) = q11EdgeS001G023082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082F03AtanDown ^ 2) 5 q11EdgeS001G023082F03AtanP5 q11EdgeS001G023082F03AtanP6 q11EdgeS001G023082F03AtanP5_exact hBridge19
def q11EdgeS001G023082F03AtanSeries : QI := ⟨((758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Rat) / (6435 * 2 ^ 481)), ((758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G023082F03AtanShifted : QI := ⟨((758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Rat) / (6435 * 2 ^ 481)), ((758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G023082F03AtanPositive : QI := ⟨((1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877 : Rat) / (122737884521484375 * 2 ^ 481)), ((1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS001G023082F03AtanValue : QI := ⟨((213295060893 : Rat) / 137438953472), ((853180243573 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_828a6e4f67139b1c : q11EdgeS001G023082F03AtanSeries.lo = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66db847e9c2f621c : q11EdgeS001G023082F03AtanSeries.hi = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanSeries_exact : atser q11EdgeS001G023082F03AtanRatio = q11EdgeS001G023082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082F03AtanRatio q11EdgeS001G023082F03AtanDown q11EdgeS001G023082F03AtanUp q11EdgeS001G023082F03AtanH0 q11EdgeS001G023082F03AtanP6 q11EdgeS001G023082F03AtanSeries
    q11EdgeS001G023082F03AtanDown_exact q11EdgeS001G023082F03AtanUp_exact q11EdgeS001G023082F03AtanH0_exact q11EdgeS001G023082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03AtanDown = N3.frac (2593850273) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G023082F03AtanUp = N3.frac (20750802185) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082F03AtanH0 = N3.frac (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0f92b6f1c22c6a13
  have hBridge7 : q11EdgeS001G023082F03AtanP6 = N3.frac (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9515587e3d67944b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2593850273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2593850273 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (2593850273 : Int) * (1190287958660318482284951902593329713207538876205343210850707433125077604590047796533314511796049171141982797814931 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (3087428746519679809541768156333577684582386419703342691523804037654611787812081530120986300017043862888055801873562577826163 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanH0) = N3.frac (3087428746519679809541768156333577684582386419703342691523804037654611787812081530120986300017043862888055801873562577826163) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2593850273 : Int) * (92755322533945694206733384840600442951823984543034226937418894184762349682017644844727959617159310794942169576321 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) = N3.frac (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) / (13 : Rat)) = N3.frac (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((3087428746519679809541768156333577684582386419703342691523804037654611787812081530120986300017043862888055801873562577826163 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanH0) - ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) / (13 : Rat))) = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((3087428746519679809541768156333577684582386419703342691523804037654611787812081530120986300017043862888055801873562577826163 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (240593418676878090685309908707005520434509568154897109789967952596503933162822931271314660663701653789952593574752520185633 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (758158441602264441335623538147844737137195687066901611811811535843748108492853840566546892090700432789805684362863865530734994563640966467777767631 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanH0) + ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) / (13 : Rat))) = N3.frac (758158441602264441335623538147844737137195687066901611811811535843748108492853840566546892090700432789805684362863865530734994563640966467777767631) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20750802185 : Int) * 137438953472 - (2593850273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G023082F03AtanUp - q11EdgeS001G023082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((758158441602264441335623538147844737137195687066901611811811535843748108492853840566546892090700432789805684362863865530734994563640966467777767631 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanH0) + ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F03AtanUp - q11EdgeS001G023082F03AtanDown)) = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082F03AtanSeries.lo = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_828a6e4f67139b1c
  have hBridge52 : q11EdgeS001G023082F03AtanSeries.hi = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66db847e9c2f621c
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanH0) - ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) / (13 : Rat))) = q11EdgeS001G023082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanH0) + ((q11EdgeS001G023082F03AtanDown * q11EdgeS001G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G023082F03AtanUp - q11EdgeS001G023082F03AtanDown)) = q11EdgeS001G023082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b8082f5ce40620c : q11EdgeS001G023082F03AtanShifted.lo = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0876e9f765dd208b : q11EdgeS001G023082F03AtanShifted.hi = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanShifted_exact : atanS q11EdgeS001G023082F03AtanReduced = q11EdgeS001G023082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082F03AtanReduced q11EdgeS001G023082F03AtanRatio q11EdgeS001G023082F03AtanIndex q11EdgeS001G023082F03AtanSeries q11EdgeS001G023082F03AtanShifted
    q11EdgeS001G023082F03AtanIndex_exact q11EdgeS001G023082F03AtanRatio_exact q11EdgeS001G023082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03AtanSeries.lo = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_828a6e4f67139b1c
  have hBridge5 : q11EdgeS001G023082F03AtanSeries.hi = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66db847e9c2f621c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082F03AtanSeries.lo) = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082F03AtanSeries.hi) = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082F03AtanShifted.lo = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b8082f5ce40620c
  have hBridge17 : q11EdgeS001G023082F03AtanShifted.hi = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0876e9f765dd208b
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082F03AtanSeries.lo) = q11EdgeS001G023082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082F03AtanSeries.hi) = q11EdgeS001G023082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0544dcdb26e769d3 : q11EdgeS001G023082F03AtanPositive.lo = N3.frac (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2005e4ca088cb160 : q11EdgeS001G023082F03AtanPositive.hi = N3.frac (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082F03AtanPositive_exact : atanP q11EdgeS001G023082F03AtanMagnitude = q11EdgeS001G023082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082F03AtanMagnitude q11EdgeS001G023082F03AtanReduced q11EdgeS001G023082F03AtanShifted q11EdgeS001G023082F03AtanPositive
    q11EdgeS001G023082F03AtanReduced_exact q11EdgeS001G023082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03AtanMagnitude = N3.frac (1848237043378173055869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (1848237043378173055869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813355737615673055868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082F03AtanShifted.lo = N3.frac (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b8082f5ce40620c
  have hBridge24 : q11EdgeS001G023082F03AtanShifted.hi = N3.frac (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0876e9f765dd208b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (758158441638805122514078462684445508260315290024446003655740377389930838428224261027560295501669490690923407365860012613050016868346397416841324751 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F03AtanShifted.hi) = N3.frac (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (758158441602264441335385350663354627827417230257281676346581371371274760354161772293476353196869238087847082848806800893482941496001961472793990961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F03AtanShifted.lo) = N3.frac (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082F03AtanPositive.lo = N3.frac (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0544dcdb26e769d3
  have hBridge46 : q11EdgeS001G023082F03AtanPositive.hi = N3.frac (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2005e4ca088cb160
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082F03AtanShifted.hi) = q11EdgeS001G023082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082F03AtanShifted.lo) = q11EdgeS001G023082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082F03AtanValue_exact : atanI q11EdgeS001G023082F03AtanArgument = q11EdgeS001G023082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082F03AtanArgument q11EdgeS001G023082F03AtanMagnitude q11EdgeS001G023082F03AtanPositive q11EdgeS001G023082F03AtanValue
    q11EdgeS001G023082F03AtanMagnitude_exact q11EdgeS001G023082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03AtanArgument = N3.frac (1848237043378173055869) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (1848237043378173055869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848237043378173055869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082F03AtanPositive.lo = N3.frac (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0544dcdb26e769d3
  have hBridge10 : q11EdgeS001G023082F03AtanPositive.hi = N3.frac (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2005e4ca088cb160
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1706360487144 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314282913661344464943796754160385401144720845251371855256639838598514553913483621860455117204599741493244453295604006273570550766670321123079688199138270408343552 rfl
  have hInt13 : (1189261904454363311894646790124672752961231780499785903387680121678043501565542717728940191859266209614201363106316976461531452950450952329103640495246422950184877 : Int) * 1099511627776 < ((1706360487144 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 452030712486246554074017049463539814671480519191418723805962205895704926193068188040750699949848608818549305164107130290005488490235048290142711800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS001G023082F03AtanPositive.lo) = N3.frac (1706360487144) 1099511627776 := root129_rdn_cert (1706360487144 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1706360487146 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314282917879193330900865358059565643513921623161973867351828492621054028283272085656030045655387201140761115730219344694793108187935102408072589058772085415870463 rfl
  have hInt17 : (1189261904455060270081360535837600094050905849742346377384492585371646005754687791411457751172045677583291214910081108390236705376407811004628722340052373137094739 : Int) * 1099511627776 ≤ (1706360487146 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 452030708268397688116948445564359572302279741280816711710773551873165451823279724245175771499061149171032642729491791868782931068970267005149810941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS001G023082F03AtanPositive.hi) = N3.frac (1706360487146) 1099511627776 := root129_rup_cert (1706360487146 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082F03AtanValue.lo = N3.frac (213295060893) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G023082F03AtanValue.hi = N3.frac (853180243573) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706360487144 : Int) * 137438953472 = (213295060893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082F03AtanPositive.lo) = q11EdgeS001G023082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706360487146 : Int) * 549755813888 = (853180243573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082F03AtanPositive.hi) = q11EdgeS001G023082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082F03 : EV := ⟨⟨((2609520023137 : Rat) / 549755813888), ((5219040046281 : Rat) / 1099511627776)⟩, ⟨((3903679906753 : Rat) / 2199023255552), ((3903679906755 : Rat) / 2199023255552)⟩, ⟨((213295060893 : Rat) / 137438953472), ((853180243573 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G023082F03AtU_exact : edge q11EdgeS001G023082F03U q11EdgeS001G023082Y = q11EdgeS001G023082F03 := by
  refine q11Edge082_exact q11EdgeS001G023082F03U q11EdgeS001G023082Y q11EdgeS001G023082F03LogArgument q11EdgeS001G023082F03AtanArgument q11EdgeS001G023082F03LogValue q11EdgeS001G023082F03AtanValue q11EdgeS001G023082F03
    q11EdgeS001G023082F03LogArgument_exact q11EdgeS001G023082F03AtanArgument_exact q11EdgeS001G023082F03LogValue_exact q11EdgeS001G023082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082F03U = N3.frac (1848237043378173055869) (313242445333504405000) := rfl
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
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (1848237043378173055869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848237043378173055869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082F03LogValue.lo = N3.frac (3903679906753) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082F03LogValue.hi = N3.frac (3903679906755) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903679906753 : Int) * (2199023255552 : Int) = (3903679906753 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) = N3.frac (3903679906753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903679906755 : Int) * (2199023255552 : Int) = (3903679906755 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) = N3.frac (3903679906755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082F03AtanValue.lo = N3.frac (213295060893) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G023082F03AtanValue.hi = N3.frac (853180243573) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903679906753 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704656651201 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704656651201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1848237043378173055869 : Int) * (1704656651201 : Int) * (688827421914352247064032706560000 : Int) = (3150609568990673853635098218948669 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) - (1 : Rat))) = N3.frac (3150609568990673853635098218948669) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269073211685293846509387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (213295060893 : Int) * (269073211685293846509387776 : Int) = (46500063978998683099453125 : Int) * 62648489066700881 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.lo) = N3.frac (46500063978998683099453125) (269073211685293846509387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269073211685293846509387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3150609568990673853635098218948669 : Int) * 269073211685293846509387776 + (46500063978998683099453125 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (3269649732776910482369698218948669 : Int) * 688827421914352247064032706560000 * 269073211685293846509387776 := rfl
  have hBridge57 : ((q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.lo)) = N3.frac (3269649732776910482369698218948669) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903679906755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704656651203 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704656651203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1848237043378173055869 : Int) * (1704656651203 : Int) * (688827421914352247064032706560000 : Int) = (3150609568994370327721854565060407 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) - (1 : Rat))) = N3.frac (3150609568994370327721854565060407) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (853180243573 : Int) * (1076292846741175386037551104 : Int) = (186000255916212740558828125 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.hi) = N3.frac (186000255916212740558828125) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3150609568994370327721854565060407 : Int) * 1076292846741175386037551104 + (186000255916212740558828125 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (3269649732780746481679504565060407 : Int) * 688827421914352247064032706560000 * 1076292846741175386037551104 := rfl
  have hBridge77 : ((q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.hi)) = N3.frac (3269649732780746481679504565060407) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5219040046274 : Int) * 688827421914352247064032706560000 ≤ (3269649732776910482369698218948669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223191956739101048187236221190144 rfl
  have hInt80 : (3269649732776910482369698218948669 : Int) * 1099511627776 < ((5219040046274 : Int)+1) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465635465175251198876796485369855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.lo))) = N3.frac (5219040046274) 1099511627776 := root129_rdn_cert (5219040046274 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5219040046281 : Int)-1) * 688827421914352247064032706560000 < (3269649732780746481679504565060407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307953270525775698454936742264831 rfl
  have hInt84 : (3269649732780746481679504565060407 : Int) * 1099511627776 ≤ (5219040046281 : Int) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380874151388576548609095964295168 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.hi))) = N3.frac (5219040046281) 1099511627776 := root129_rup_cert (5219040046281 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082F03.g.lo = N3.frac (2609520023137) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5219040046274 : Int) * 549755813888 = (2609520023137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.lo))) = q11EdgeS001G023082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082F03.g.hi = N3.frac (5219040046281) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5219040046281 : Int) * 1099511627776 = (5219040046281 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082F03AtanValue.hi))) = q11EdgeS001G023082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082F03.l.lo = N3.frac (3903679906753) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903679906753 : Int) * 2199023255552 = (3903679906753 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.lo) = q11EdgeS001G023082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082F03.l.hi = N3.frac (3903679906755) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903679906755 : Int) * 2199023255552 = (3903679906755 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082F03LogValue.hi) = q11EdgeS001G023082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082F03.a.lo = N3.frac (213295060893) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213295060893 : Int) * 137438953472 = (213295060893 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G023082F03AtanValue.lo = q11EdgeS001G023082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082F03.a.hi = N3.frac (853180243573) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853180243573 : Int) * 549755813888 = (853180243573 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G023082F03AtanValue.hi = q11EdgeS001G023082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082F03_exact : edge (q11EdgeS001G023082X + frequencyEdge 3) q11EdgeS001G023082Y = q11EdgeS001G023082F03 := by
  rw [q11EdgeS001G023082F03U_exact]
  exact q11EdgeS001G023082F03AtU_exact

end Li2Lean.P0.Q11Data
end
