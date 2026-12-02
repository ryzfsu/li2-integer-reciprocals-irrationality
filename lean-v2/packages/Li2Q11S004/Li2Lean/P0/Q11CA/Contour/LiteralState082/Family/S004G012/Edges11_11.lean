/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082F02U : Rat := ((25840801249783243421621 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082F02LogArgument : Rat := ((682351410954325294474225911066770571570267641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082F02AtanArgument : Rat := ((25840801249783243421621 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082F02U_exact : q11EdgeS004G012082X + frequencyEdge 2 = q11EdgeS004G012082F02U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 2 + (5 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (25840801249783243421621 : Int) * 5556984104937970645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G012082X + frequencyEdge 2) = N3.frac (25840801249783243421621) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082F02U = N3.frac (25840801249783243421621) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25840801249783243421621 : Int) * 5556984104937970645000 = (25840801249783243421621 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X + frequencyEdge 2) = q11EdgeS004G012082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082F02LogArgument_exact : q11EdgeS004G012082F02U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082F02LogArgument := by
  have hBridge1 : q11EdgeS004G012082F02U = N3.frac (25840801249783243421621) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25840801249783243421621 : Int) * (25840801249783243421621 : Int) * (30880072342533258745447043090881716025000000 : Int) = (667747009230799235177003411066770571570267641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082F02U * q11EdgeS004G012082F02U) = N3.frac (667747009230799235177003411066770571570267641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02U ^ 2) = (q11EdgeS004G012082F02U * q11EdgeS004G012082F02U) := pow_two q11EdgeS004G012082F02U
  have hBridge8 : (q11EdgeS004G012082F02U ^ 2) = N3.frac (667747009230799235177003411066770571570267641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((667747009230799235177003411066770571570267641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (682351410954325294474225911066770571570267641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082F02U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (682351410954325294474225911066770571570267641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082F02LogArgument = N3.frac (682351410954325294474225911066770571570267641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (682351410954325294474225911066770571570267641 : Int) * 30880072342533258745447043090881716025000000 = (682351410954325294474225911066770571570267641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082F02U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082F02AtanArgument_exact : q11EdgeS004G012082F02U / q11EdgeS004G012082Y = q11EdgeS004G012082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G012082F02U = N3.frac (25840801249783243421621) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25840801249783243421621 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (25840801249783243421621 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082F02U / q11EdgeS004G012082Y) = N3.frac (25840801249783243421621) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082F02AtanArgument = N3.frac (25840801249783243421621) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25840801249783243421621 : Int) * 3821570583350000000000 = (25840801249783243421621 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082F02U / q11EdgeS004G012082Y) = q11EdgeS004G012082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082F02LogK : Int := 5
def q11EdgeS004G012082F02LogDown : Rat := ((759240965997 : Rat) / 1099511627776)
def q11EdgeS004G012082F02LogUp : Rat := ((379620482999 : Rat) / 549755813888)
def q11EdgeS004G012082F02LogY : Rat := ((-340270661779 : Rat) / 1858752593773)
theorem q11EdgeS004G012082F02LogK_exact : logRed q11EdgeS004G012082F02LogArgument = q11EdgeS004G012082F02LogK := by
  have hBridge1 : q11EdgeS004G012082F02LogArgument = N3.frac (682351410954325294474225911066770571570267641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9070569125734929267804349898660121606917961 : Int) * 682351410954325294474225911066770571570267641 + (-200430736445490687867522117592671835383985196 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082F02LogArgument.num = (682351410954325294474225911066770571570267641 : Int) ∧ q11EdgeS004G012082F02LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (9070569125734929267804349898660121606917961) (-200430736445490687867522117592671835383985196) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 682351410954325294474225911066770571570267641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (682351410954325294474225911066770571570267641 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 682351410954325294474225911066770571570267641 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (494081157480532139927152689454107456400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (682351410954325294474225911066770571570267641 : Int) * 1 * (494081157480532139927152689454107456400000000 : Int) = (682351410954325294474225911066770571570267641 : Int) * 30880072342533258745447043090881716025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082F02LogArgument / pow2z (4 : Int)) = N3.frac (682351410954325294474225911066770571570267641) (494081157480532139927152689454107456400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (494081157480532139927152689454107456400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494081157480532139927152689454107456399999999 rfl
  have hInt41 : (4 : Int) * 494081157480532139927152689454107456400000000 < (682351410954325294474225911066770571570267641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70729602940847323714066975383881889110802922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G012082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G012082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 682351410954325294474225911066770571570267641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G012082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G012082F02LogDown_exact : rdn (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK) = q11EdgeS004G012082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogArgument = N3.frac (682351410954325294474225911066770571570267641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (988162314961064279854305378908214912800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (682351410954325294474225911066770571570267641 : Int) * 1 * (988162314961064279854305378908214912800000000 : Int) = (682351410954325294474225911066770571570267641 : Int) * 30880072342533258745447043090881716025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK) = N3.frac (682351410954325294474225911066770571570267641) (988162314961064279854305378908214912800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (988162314961064279854305378908214912800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (759240965997 : Int) * 988162314961064279854305378908214912800000000 ≤ (682351410954325294474225911066770571570267641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770312835372707252875324177605762258289596416 rfl
  have hInt18 : (682351410954325294474225911066770571570267641 : Int) * 1099511627776 < ((759240965997 : Int)+1) * 988162314961064279854305378908214912800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217849479588357026978981201302452654510403583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK)) = N3.frac (759240965997) 1099511627776 := root129_rdn_cert (759240965997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F02LogDown = N3.frac (759240965997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (759240965997 : Int) * 1099511627776 = (759240965997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK)) = q11EdgeS004G012082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F02LogUp_exact : rup (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK) = q11EdgeS004G012082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogArgument = N3.frac (682351410954325294474225911066770571570267641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (988162314961064279854305378908214912800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (682351410954325294474225911066770571570267641 : Int) * 1 * (988162314961064279854305378908214912800000000 : Int) = (682351410954325294474225911066770571570267641 : Int) * 30880072342533258745447043090881716025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK) = N3.frac (682351410954325294474225911066770571570267641) (988162314961064279854305378908214912800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (988162314961064279854305378908214912800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((759240965998 : Int)-1) * 988162314961064279854305378908214912800000000 < (682351410954325294474225911066770571570267641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770312835372707252875324177605762258289596415 rfl
  have hInt18 : (682351410954325294474225911066770571570267641 : Int) * 1099511627776 ≤ (759240965998 : Int) * 988162314961064279854305378908214912800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217849479588357026978981201302452654510403584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK)) = N3.frac (759240965998) 1099511627776 := root129_rup_cert (759240965998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F02LogUp = N3.frac (379620482999) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (759240965998 : Int) * 549755813888 = (379620482999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082F02LogArgument / pow2z q11EdgeS004G012082F02LogK)) = q11EdgeS004G012082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F02LogY_exact : logCoordinate q11EdgeS004G012082F02LogDown = q11EdgeS004G012082F02LogY := by
  have hBridge1 : q11EdgeS004G012082F02LogDown = N3.frac (759240965997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((759240965997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-340270661779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082F02LogDown - (1 : Rat)) = N3.frac (-340270661779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((759240965997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1858752593773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082F02LogDown + (1 : Rat)) = N3.frac (1858752593773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-340270661779 : Int) * 1099511627776 * (1858752593773 : Int) = (-340270661779 : Int) * 1099511627776 * (1858752593773 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082F02LogDown - (1 : Rat)) / (q11EdgeS004G012082F02LogDown + (1 : Rat))) = N3.frac (-340270661779) (1858752593773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082F02LogDown = ((q11EdgeS004G012082F02LogDown - (1 : Rat)) / (q11EdgeS004G012082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082F02LogDown = N3.frac (-340270661779) (1858752593773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt23 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-340270661779 : Int) * 1858752593773 = (-340270661779 : Int) * 1858752593773 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082F02LogDown = q11EdgeS004G012082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082F02LogH0 : Rat := ((1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252 : Rat) / 1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785)
def q11EdgeS004G012082F02LogH1 : Rat := ((167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387 : Rat) / 493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665)
def q11EdgeS004G012082F02LogH2 : Rat := ((29282489293928103286143236085342668190610790973543603863603738568759898541152 : Rat) / 142900176208672351790578501330381255347190891451230126226256748359171827480385)
def q11EdgeS004G012082F02LogH3 : Rat := ((1213385794822000790452338355546020347118044677000415 : Rat) / 8272172550461479643500466926772797808774942918679813)
def q11EdgeS004G012082F02LogH4 : Rat := ((39046630362844074245134388 : Rat) / 342041159280927660679177371)
def q11EdgeS004G012082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F02LogP1 : Rat := ((115784123267518611444841 : Rat) / 3454961204857855158375529)
def q11EdgeS004G012082F02LogP2 : Rat := ((13405963200827944696203563588261814069585515281 : Rat) / 11936756927072842198413372188705335943398186029841)
def q11EdgeS004G012082F02LogP3 : Rat := ((1552197695764481111108558930874325287421885694715431589220884894115321 : Rat) / 41241032094854935581696537180485210778410069682894697323595021171478160889)
def q11EdgeS004G012082F02LogP4 : Rat := ((179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961 : Rat) / 142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281)
def q11EdgeS004G012082F02LogP5 : Rat := ((20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201 : Rat) / 492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649)
def q11EdgeS004G012082F02LogP6 : Rat := ((2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041 : Rat) / 1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321)
theorem q11EdgeS004G012082F02LogH6_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 6 0 = q11EdgeS004G012082F02LogH6 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082F02LogH5_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 5 1 = q11EdgeS004G012082F02LogH5 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115784123267518611444841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3454961204857855158375529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH6)) = q11EdgeS004G012082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 5 0 q11EdgeS004G012082F02LogH6 q11EdgeS004G012082F02LogH5 q11EdgeS004G012082F02LogH6_exact hBridge32
theorem q11EdgeS004G012082F02LogH4_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 4 2 = q11EdgeS004G012082F02LogH4 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH4 = N3.frac (39046630362844074245134388) (342041159280927660679177371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38004573253436406742130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115784123267518611444841 : Int) * (1 : Int) * (38004573253436406742130819 : Int) = (115784123267518611444841 : Int) * 3454961204857855158375529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH5) = N3.frac (115784123267518611444841) (38004573253436406742130819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38004573253436406742130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342041159280927660679177371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38004573253436406742130819 + (115784123267518611444841 : Int) * 9) * (342041159280927660679177371 : Int) = (39046630362844074245134388 : Int) * 9 * 38004573253436406742130819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH5)) = N3.frac (39046630362844074245134388) (342041159280927660679177371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342041159280927660679177371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342041159280927660679177371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39046630362844074245134388 : Int) * 342041159280927660679177371 = (39046630362844074245134388 : Int) * 342041159280927660679177371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH5)) = q11EdgeS004G012082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 4 1 q11EdgeS004G012082F02LogH5 q11EdgeS004G012082F02LogH4 q11EdgeS004G012082F02LogH5_exact hBridge32
theorem q11EdgeS004G012082F02LogH3_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 3 3 = q11EdgeS004G012082F02LogH3 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH3 = N3.frac (1213385794822000790452338355546020347118044677000415) (8272172550461479643500466926772797808774942918679813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F02LogH4 = N3.frac (39046630362844074245134388) (342041159280927660679177371) := rfl
  have hInt19 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342041159280927660679177371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1181738935780211377642923846681828258396420416954259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115784123267518611444841 : Int) * (39046630362844074245134388 : Int) * (1181738935780211377642923846681828258396420416954259 : Int) = (4520979863112773258487786980598869817374894292308 : Int) * 3454961204857855158375529 * 342041159280927660679177371 := rfl
  have hBridge23 : ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH4) = N3.frac (4520979863112773258487786980598869817374894292308) (1181738935780211377642923846681828258396420416954259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1181738935780211377642923846681828258396420416954259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8272172550461479643500466926772797808774942918679813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1181738935780211377642923846681828258396420416954259 + (4520979863112773258487786980598869817374894292308 : Int) * 7) * (8272172550461479643500466926772797808774942918679813 : Int) = (1213385794822000790452338355546020347118044677000415 : Int) * 7 * 1181738935780211377642923846681828258396420416954259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH4)) = N3.frac (1213385794822000790452338355546020347118044677000415) (8272172550461479643500466926772797808774942918679813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8272172550461479643500466926772797808774942918679813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8272172550461479643500466926772797808774942918679813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1213385794822000790452338355546020347118044677000415 : Int) * 8272172550461479643500466926772797808774942918679813 = (1213385794822000790452338355546020347118044677000415 : Int) * 8272172550461479643500466926772797808774942918679813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH4)) = q11EdgeS004G012082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 3 2 q11EdgeS004G012082F02LogH4 q11EdgeS004G012082F02LogH3 q11EdgeS004G012082F02LogH4_exact hBridge32
theorem q11EdgeS004G012082F02LogH2_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 2 4 = q11EdgeS004G012082F02LogH2 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH2 = N3.frac (29282489293928103286143236085342668190610790973543603863603738568759898541152) (142900176208672351790578501330381255347190891451230126226256748359171827480385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F02LogH3 = N3.frac (1213385794822000790452338355546020347118044677000415) (8272172550461479643500466926772797808774942918679813) := rfl
  have hInt19 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8272172550461479643500466926772797808774942918679813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28580035241734470358115700266076251069438178290246025245251349671834365496077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115784123267518611444841 : Int) * (1213385794822000790452338355546020347118044677000415 : Int) * (28580035241734470358115700266076251069438178290246025245251349671834365496077 : Int) = (140490810438726585605507163853283424234522536659515723670477779385106609015 : Int) * 3454961204857855158375529 * 8272172550461479643500466926772797808774942918679813 := rfl
  have hBridge23 : ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH3) = N3.frac (140490810438726585605507163853283424234522536659515723670477779385106609015) (28580035241734470358115700266076251069438178290246025245251349671834365496077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28580035241734470358115700266076251069438178290246025245251349671834365496077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142900176208672351790578501330381255347190891451230126226256748359171827480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28580035241734470358115700266076251069438178290246025245251349671834365496077 + (140490810438726585605507163853283424234522536659515723670477779385106609015 : Int) * 5) * (142900176208672351790578501330381255347190891451230126226256748359171827480385 : Int) = (29282489293928103286143236085342668190610790973543603863603738568759898541152 : Int) * 5 * 28580035241734470358115700266076251069438178290246025245251349671834365496077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH3)) = N3.frac (29282489293928103286143236085342668190610790973543603863603738568759898541152) (142900176208672351790578501330381255347190891451230126226256748359171827480385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142900176208672351790578501330381255347190891451230126226256748359171827480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142900176208672351790578501330381255347190891451230126226256748359171827480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29282489293928103286143236085342668190610790973543603863603738568759898541152 : Int) * 142900176208672351790578501330381255347190891451230126226256748359171827480385 = (29282489293928103286143236085342668190610790973543603863603738568759898541152 : Int) * 142900176208672351790578501330381255347190891451230126226256748359171827480385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH3)) = q11EdgeS004G012082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 2 3 q11EdgeS004G012082F02LogH3 q11EdgeS004G012082F02LogH2 q11EdgeS004G012082F02LogH3_exact hBridge32
theorem q11EdgeS004G012082F02LogH1_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 1 5 = q11EdgeS004G012082F02LogH1 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH1 = N3.frac (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387) (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F02LogH2 = N3.frac (29282489293928103286143236085342668190610790973543603863603738568759898541152) (142900176208672351790578501330381255347190891451230126226256748359171827480385) := rfl
  have hInt19 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142900176208672351790578501330381255347190891451230126226256748359171827480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115784123267518611444841 : Int) * (29282489293928103286143236085342668190610790973543603863603738568759898541152 : Int) * (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) = (3390447349987965539599581387497199449437058604034062279039988010692755932767390448591631406816596832 : Int) * 3454961204857855158375529 * 142900176208672351790578501330381255347190891451230126226256748359171827480385 := rfl
  have hBridge23 : ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH2) = N3.frac (3390447349987965539599581387497199449437058604034062279039988010692755932767390448591631406816596832) (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 + (3390447349987965539599581387497199449437058604034062279039988010692755932767390448591631406816596832 : Int) * 3) * (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) = (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387 : Int) * 3 * 493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH2)) = N3.frac (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387) (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387 : Int) * 493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 = (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387 : Int) * 493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH2)) = q11EdgeS004G012082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 1 4 q11EdgeS004G012082F02LogH2 q11EdgeS004G012082F02LogH1 q11EdgeS004G012082F02LogH2_exact hBridge32
theorem q11EdgeS004G012082F02LogH0_exact : hsum (q11EdgeS004G012082F02LogY ^ 2) 0 6 = q11EdgeS004G012082F02LogH0 := by
  have hBridge1 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt2 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge6 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge8 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F02LogH0 = N3.frac (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252) (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F02LogH1 = N3.frac (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387) (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665) := rfl
  have hInt19 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115784123267518611444841 : Int) * (167961969006092777898689673520808681622471610730159020168730357753394004665552325532073582499387096387 : Int) * (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) = (19447329323656586669684927432991433046005323703843738231862487169427374734258110059575268224748805774728352490383213800889467 : Int) * 3454961204857855158375529 * 493714564968314437077270276399934446519103656378374873669071109228103746198354805250445853277711498665 := rfl
  have hBridge23 : ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH1) = N3.frac (19447329323656586669684927432991433046005323703843738231862487169427374734258110059575268224748805774728352490383213800889467) (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 + (19447329323656586669684927432991433046005323703843738231862487169427374734258110059575268224748805774728352490383213800889467 : Int) * 1) * (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) = (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252 : Int) * 1 * 1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH1)) = N3.frac (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252) (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252 : Int) * 1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 = (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252 : Int) * 1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F02LogY ^ 2) * q11EdgeS004G012082F02LogH1)) = q11EdgeS004G012082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 0 5 q11EdgeS004G012082F02LogH1 q11EdgeS004G012082F02LogH0 q11EdgeS004G012082F02LogH1_exact hBridge32
theorem q11EdgeS004G012082F02LogP0_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F02LogP0 := by
  have hBridge1 : q11EdgeS004G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082F02LogP1_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F02LogP1 := by
  have hBridge1 : q11EdgeS004G012082F02LogP1 = N3.frac (115784123267518611444841) (3454961204857855158375529) := rfl
  have hBridge2 : q11EdgeS004G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt4 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge8 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge10 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (115784123267518611444841 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1 * 3454961204857855158375529 := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogP0 * (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115784123267518611444841 : Int) * 3454961204857855158375529 = (115784123267518611444841 : Int) * 3454961204857855158375529 := rfl
  have hBridge19 : (q11EdgeS004G012082F02LogP0 * (q11EdgeS004G012082F02LogY ^ 2)) = q11EdgeS004G012082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 0 q11EdgeS004G012082F02LogP0 q11EdgeS004G012082F02LogP1 q11EdgeS004G012082F02LogP0_exact hBridge19
theorem q11EdgeS004G012082F02LogP2_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F02LogP2 := by
  have hBridge1 : q11EdgeS004G012082F02LogP2 = N3.frac (13405963200827944696203563588261814069585515281) (11936756927072842198413372188705335943398186029841) := rfl
  have hBridge2 : q11EdgeS004G012082F02LogP1 = N3.frac (115784123267518611444841) (3454961204857855158375529) := rfl
  have hBridge3 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt4 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge8 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge10 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge9.trans hBridge8
  have hInt11 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11936756927072842198413372188705335943398186029841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115784123267518611444841 : Int) * (115784123267518611444841 : Int) * (11936756927072842198413372188705335943398186029841 : Int) = (13405963200827944696203563588261814069585515281 : Int) * 3454961204857855158375529 * 3454961204857855158375529 := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogP1 * (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (13405963200827944696203563588261814069585515281) (11936756927072842198413372188705335943398186029841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11936756927072842198413372188705335943398186029841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11936756927072842198413372188705335943398186029841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13405963200827944696203563588261814069585515281 : Int) * 11936756927072842198413372188705335943398186029841 = (13405963200827944696203563588261814069585515281 : Int) * 11936756927072842198413372188705335943398186029841 := rfl
  have hBridge19 : (q11EdgeS004G012082F02LogP1 * (q11EdgeS004G012082F02LogY ^ 2)) = q11EdgeS004G012082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 1 q11EdgeS004G012082F02LogP1 q11EdgeS004G012082F02LogP2 q11EdgeS004G012082F02LogP1_exact hBridge19
theorem q11EdgeS004G012082F02LogP3_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F02LogP3 := by
  have hBridge1 : q11EdgeS004G012082F02LogP3 = N3.frac (1552197695764481111108558930874325287421885694715431589220884894115321) (41241032094854935581696537180485210778410069682894697323595021171478160889) := rfl
  have hBridge2 : q11EdgeS004G012082F02LogP2 = N3.frac (13405963200827944696203563588261814069585515281) (11936756927072842198413372188705335943398186029841) := rfl
  have hBridge3 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt4 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge8 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge10 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge9.trans hBridge8
  have hInt11 : (11936756927072842198413372188705335943398186029841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41241032094854935581696537180485210778410069682894697323595021171478160889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13405963200827944696203563588261814069585515281 : Int) * (115784123267518611444841 : Int) * (41241032094854935581696537180485210778410069682894697323595021171478160889 : Int) = (1552197695764481111108558930874325287421885694715431589220884894115321 : Int) * 11936756927072842198413372188705335943398186029841 * 3454961204857855158375529 := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogP2 * (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (1552197695764481111108558930874325287421885694715431589220884894115321) (41241032094854935581696537180485210778410069682894697323595021171478160889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41241032094854935581696537180485210778410069682894697323595021171478160889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41241032094854935581696537180485210778410069682894697323595021171478160889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1552197695764481111108558930874325287421885694715431589220884894115321 : Int) * 41241032094854935581696537180485210778410069682894697323595021171478160889 = (1552197695764481111108558930874325287421885694715431589220884894115321 : Int) * 41241032094854935581696537180485210778410069682894697323595021171478160889 := rfl
  have hBridge19 : (q11EdgeS004G012082F02LogP2 * (q11EdgeS004G012082F02LogY ^ 2)) = q11EdgeS004G012082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 2 q11EdgeS004G012082F02LogP2 q11EdgeS004G012082F02LogP3 q11EdgeS004G012082F02LogP2_exact hBridge19
theorem q11EdgeS004G012082F02LogP4_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F02LogP4 := by
  have hBridge1 : q11EdgeS004G012082F02LogP4 = N3.frac (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961) (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281) := rfl
  have hBridge2 : q11EdgeS004G012082F02LogP3 = N3.frac (1552197695764481111108558930874325287421885694715431589220884894115321) (41241032094854935581696537180485210778410069682894697323595021171478160889) := rfl
  have hBridge3 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt4 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge8 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge10 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge9.trans hBridge8
  have hInt11 : (41241032094854935581696537180485210778410069682894697323595021171478160889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1552197695764481111108558930874325287421885694715431589220884894115321 : Int) * (115784123267518611444841 : Int) * (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 : Int) = (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961 : Int) * 41241032094854935581696537180485210778410069682894697323595021171478160889 * 3454961204857855158375529 := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogP3 * (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961) (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961 : Int) * 142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 = (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961 : Int) * 142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 := rfl
  have hBridge19 : (q11EdgeS004G012082F02LogP3 * (q11EdgeS004G012082F02LogY ^ 2)) = q11EdgeS004G012082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 3 q11EdgeS004G012082F02LogP3 q11EdgeS004G012082F02LogP4 q11EdgeS004G012082F02LogP3_exact hBridge19
theorem q11EdgeS004G012082F02LogP5_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F02LogP5 := by
  have hBridge1 : q11EdgeS004G012082F02LogP5 = N3.frac (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201) (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649) := rfl
  have hBridge2 : q11EdgeS004G012082F02LogP4 = N3.frac (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961) (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281) := rfl
  have hBridge3 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt4 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge8 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge10 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge9.trans hBridge8
  have hInt11 : (142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179719849341953032258565798766167273966652945991216348357517764085891305493703404922284508961 : Int) * (115784123267518611444841 : Int) * (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 : Int) = (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201 : Int) * 142486165936021482561982763751784833050246365477164465705359627482858224011069207864486537742485281 * 3454961204857855158375529 := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogP4 * (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201) (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201 : Int) * 492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 = (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201 : Int) * 492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 := rfl
  have hBridge19 : (q11EdgeS004G012082F02LogP4 * (q11EdgeS004G012082F02LogY ^ 2)) = q11EdgeS004G012082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 4 q11EdgeS004G012082F02LogP4 q11EdgeS004G012082F02LogP5 q11EdgeS004G012082F02LogP4_exact hBridge19
theorem q11EdgeS004G012082F02LogP6_exact : (q11EdgeS004G012082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F02LogP6 := by
  have hBridge1 : q11EdgeS004G012082F02LogP6 = N3.frac (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041) (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321) := rfl
  have hBridge2 : q11EdgeS004G012082F02LogP5 = N3.frac (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201) (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649) := rfl
  have hBridge3 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hInt4 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge8 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge10 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge9.trans hBridge8
  have hInt11 : (492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20808705189828563492284046966108604048492894011115423347065763632379776755703417197424773384439657336097736421720201 : Int) * (115784123267518611444841 : Int) * (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 : Int) = (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041 : Int) * 492284175537893060807580588301506263860801051392874901305270643322098298313581859330438112346745138380133763076827153088649 * 3454961204857855158375529 := rfl
  have hBridge15 : (q11EdgeS004G012082F02LogP5 * (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041) (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041 : Int) * 1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 = (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041 : Int) * 1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 := rfl
  have hBridge19 : (q11EdgeS004G012082F02LogP5 * (q11EdgeS004G012082F02LogY ^ 2)) = q11EdgeS004G012082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02LogY ^ 2) 5 q11EdgeS004G012082F02LogP5 q11EdgeS004G012082F02LogP6 q11EdgeS004G012082F02LogP5_exact hBridge19
def q11EdgeS004G012082F02LogPositive : QI := ⟨((212716585655 : Rat) / 68719476736), ((3403465371663 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F02LogPositive_exact : logPos q11EdgeS004G012082F02LogArgument q11EdgeS004G012082F02LogK = q11EdgeS004G012082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082F02LogArgument q11EdgeS004G012082F02LogK q11EdgeS004G012082F02LogDown q11EdgeS004G012082F02LogUp q11EdgeS004G012082F02LogY q11EdgeS004G012082F02LogH0 q11EdgeS004G012082F02LogP6 q11EdgeS004G012082F02LogPositive
    q11EdgeS004G012082F02LogDown_exact q11EdgeS004G012082F02LogUp_exact q11EdgeS004G012082F02LogY_exact q11EdgeS004G012082F02LogH0_exact q11EdgeS004G012082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F02LogDown = N3.frac (759240965997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082F02LogUp = N3.frac (379620482999) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082F02LogY = N3.frac (-340270661779) (1858752593773) := rfl
  have hBridge7 : q11EdgeS004G012082F02LogH0 = N3.frac (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252) (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785) := rfl
  have hBridge8 : q11EdgeS004G012082F02LogP6 = N3.frac (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041) (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (759240965997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 759240965996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1858752593773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1858752593772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-340270661779 : Int) * 1 < (0 : Int) * 1858752593773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340270661778 rfl
  have hBridge16 : q11EdgeS004G012082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082F02LogY) = N3.frac (340270661779) (1858752593773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-340270661779) (1858752593773))
  have hInt18 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-340270661779 : Int) * (1725211997562456042367951665897710637323680966780155271254625266280497978390819252639543327506220710261891841551589299253058252 : Int) * (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) = (-587039028119647452421140175575699504683176779994549948954186594971919140948715708593631600594885454820049353329280301026053001797676950308 : Int) * 1858752593773 * 1705764668238799455698266738464719204277675643076311533022762779111070603656561142579968059281471904487163489061206085452168785 := rfl
  have hBridge22 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0) = N3.frac (-587039028119647452421140175575699504683176779994549948954186594971919140948715708593631600594885454820049353329280301026053001797676950308) (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-587039028119647452421140175575699504683176779994549948954186594971919140948715708593631600594885454820049353329280301026053001797676950308 : Int) * (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) = (-1174078056239294904842280351151399009366353559989099897908373189943838281897431417187263201189770909640098706658560602052106003595353900616 : Int) * 1 * 3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) = N3.frac (-1174078056239294904842280351151399009366353559989099897908373189943838281897431417187263201189770909640098706658560602052106003595353900616) (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3161408657680629319656469142243484091625513586889734496731653170229857600632108667811415146005306793687691305587139035534367882960569928473656374795300338311133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340270661779 : Int) * (2409317686736564662651919503791360916812264771461464726773178144782986904315539270474262013183539533395292414850379840998474569735246933041 : Int) * (3161408657680629319656469142243484091625513586889734496731653170229857600632108667811415146005306793687691305587139035534367882960569928473656374795300338311133 : Int) = (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * 1858752593773 * 1700822728248854876362829812506960492809186427291366467745622609959953569319951210272282245830245691907912451123247853791210443239426999873769270321 := rfl
  have hBridge32 : ((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) = N3.frac (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939) (3161408657680629319656469142243484091625513586889734496731653170229857600632108667811415146005306793687691305587139035534367882960569928473656374795300338311133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1858752593773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-340270661779 : Int) * (-340270661779 : Int) * (3454961204857855158375529 : Int) = (115784123267518611444841 : Int) * 1858752593773 * 1858752593773 := rfl
  have hBridge37 : (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) = N3.frac (115784123267518611444841) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082F02LogY ^ 2) = (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogY) := pow_two q11EdgeS004G012082F02LogY
  have hBridge39 : (q11EdgeS004G012082F02LogY ^ 2) = N3.frac (115784123267518611444841) (3454961204857855158375529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3454961204857855158375529 - (115784123267518611444841 : Int) * 1) * (3454961204857855158375529 : Int) = (3339177081590336546930688 : Int) * 1 * 3454961204857855158375529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2)) = N3.frac (3339177081590336546930688) (3454961204857855158375529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3161408657680629319656469142243484091625513586889734496731653170229857600632108667811415146005306793687691305587139035534367882960569928473656374795300338311133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3454961204857855158375529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3055462191710122343210410412269903756551112464960259981486782682000817957501671531108252977257199851623562952005966437265553822378276249497072874183734146891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3339177081590336546930688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * 3454961204857855158375529 * (3055462191710122343210410412269903756551112464960259981486782682000817957501671531108252977257199851623562952005966437265553822378276249497072874183734146891776 : Int) = (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * 3161408657680629319656469142243484091625513586889734496731653170229857600632108667811415146005306793687691305587139035534367882960569928473656374795300338311133 * (3339177081590336546930688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))) = N3.frac (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939) (3055462191710122343210410412269903756551112464960259981486782682000817957501671531108252977257199851623562952005966437265553822378276249497072874183734146891776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3055462191710122343210410412269903756551112464960259981486782682000817957501671531108252977257199851623562952005966437265553822378276249497072874183734146891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * (1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 : Int) = (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * 1 * 3055462191710122343210410412269903756551112464960259981486782682000817957501671531108252977257199851623562952005966437265553822378276249497072874183734146891776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2)))) = N3.frac (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939) (1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G012082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G012082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((379620482999 : Int) * 1099511627776 - (759240965997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082F02LogUp - q11EdgeS004G012082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (759240965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (759240965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (759240965997 : Int) = (1 : Int) * 1099511627776 * (759240965997 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082F02LogUp - q11EdgeS004G012082F02LogDown) / q11EdgeS004G012082F02LogDown) = N3.frac (1) (759240965997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (196058823968066183689334668120652157712029716501616682145401888761719152273023923246112899374003657145845289420382846391206370269272726009395509426789607758888960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1174078056239294904842280351151399009366353559989099897908373189943838281897431417187263201189770909640098706658560602052106003595353900616 : Int) * 1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 - (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * 3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805) * (196058823968066183689334668120652157712029716501616682145401888761719152273023923246112899374003657145845289420382846391206370269272726009395509426789607758888960 : Int) = (-72601010056921060012029644283850759484313953022326951120805551863236305942689166584158623551949960545417335061519269091391837679569439017907138805395717740857057 : Int) * 3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 * 1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) = N3.frac (-72601010056921060012029644283850759484313953022326951120805551863236305942689166584158623551949960545417335061519269091391837679569439017907138805395717740857057) (196058823968066183689334668120652157712029716501616682145401888761719152273023923246112899374003657145845289420382846391206370269272726009395509426789607758888960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (196058823968066183689334668120652157712029716501616682145401888761719152273023923246112899374003657145845289420382846391206370269272726009395509426789607758888960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3739525298463176416193669664776843218079180078537305491359746718630202336750486817285783755760262625615030086906105926345946698556379814327154339347641139200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-72601010056921060012029644283850759484313953022326951120805551863236305942689166584158623551949960545417335061519269091391837679569439017907138805395717740857057 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 196058823968066183689334668120652157712029716501616682145401888761719152273023923246112899374003657145845289420382846391206370269272726009395509426789607758888960) * (3739525298463176416193669664776843218079180078537305491359746718630202336750486817285783755760262625615030086906105926345946698556379814327154339347641139200000000000000000000 : Int) = (11575452713582944119067225206408944161017364292404254993007383599648290743636735425769920064603076423047781703218295513026017601336629458339034011426307840187324369682688011107 : Int) * 196058823968066183689334668120652157712029716501616682145401888761719152273023923246112899374003657145845289420382846391206370269272726009395509426789607758888960 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogK : Rat) * L2.lo)) = N3.frac (11575452713582944119067225206408944161017364292404254993007383599648290743636735425769920064603076423047781703218295513026017601336629458339034011426307840187324369682688011107) (3739525298463176416193669664776843218079180078537305491359746718630202336750486817285783755760262625615030086906105926345946698556379814327154339347641139200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1174078056239294904842280351151399009366353559989099897908373189943838281897431417187263201189770909640098706658560602052106003595353900616 : Int) * 1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 + (819820123701700268597594534679723678706745500888960795575774746552366430271739098597540010412603819618025020804357755766071737973314758727841170939939 : Int) * 3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805) * (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 : Int) = (-217803029539501684785779726031404486749554626462786817677916842996362362982745348443236764735744073618547064078678541254820041098833078814269052195749451598818141 : Int) * 3170594501455209320034733904981709848801254238487679830979854258723184347805565881860080103260928929146741252676021324085910610646935975805 * 1527731095855061171605205206134951878275556232480129990743391341000408978750835765554126488628599925811781476002983218632776911189138124748536437091867073445888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) = N3.frac (-217803029539501684785779726031404486749554626462786817677916842996362362982745348443236764735744073618547064078678541254820041098833078814269052195749451598818141) (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (759240965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-217803029539501684785779726031404486749554626462786817677916842996362362982745348443236764735744073618547064078678541254820041098833078814269052195749451598818141 : Int) * 759240965997 + (1 : Int) * 588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880) * (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 : Int) = (-217803029538726994669932469942465331992948969415817218146790174516477433180729354161093248585451454599655914271445656355820996316164415167429131588819627042827101 : Int) * 588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 * 759240965997 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogUp - q11EdgeS004G012082F02LogDown) / q11EdgeS004G012082F02LogDown)) = N3.frac (-217803029538726994669932469942465331992948969415817218146790174516477433180729354161093248585451454599655914271445656355820996316164415167429131588819627042827101) (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11218575895389529248581008994330529654237540235611916474079240155890607010251460451857351267280787876845090260718317779037840095669139442981463018042923417600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-217803029538726994669932469942465331992948969415817218146790174516477433180729354161093248585451454599655914271445656355820996316164415167429131588819627042827101 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880) * (11218575895389529248581008994330529654237540235611916474079240155890607010251460451857351267280787876845090260718317779037840095669139442981463018042923417600000000000000000000 : Int) = (34726358152803965897719431991079858667426576170230599024075764973229916612614902435200240413735944850756652765060354636298324793142762760510578527759732104200831954594821619159 : Int) * 588176471904198551068004004361956473136089149504850046436205666285157456819071769738338698122010971437535868261148539173619110807818178028186528280368823276666880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogUp - q11EdgeS004G012082F02LogDown) / q11EdgeS004G012082F02LogDown)) + ((q11EdgeS004G012082F02LogK : Rat) * L2.hi)) = N3.frac (34726358152803965897719431991079858667426576170230599024075764973229916612614902435200240413735944850756652765060354636298324793142762760510578527759732104200831954594821619159) (11218575895389529248581008994330529654237540235611916474079240155890607010251460451857351267280787876845090260718317779037840095669139442981463018042923417600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3739525298463176416193669664776843218079180078537305491359746718630202336750486817285783755760262625615030086906105926345946698556379814327154339347641139200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3403465370480 : Int) * 3739525298463176416193669664776843218079180078537305491359746718630202336750486817285783755760262625615030086906105926345946698556379814327154339347641139200000000000000000000 ≤ (11575452713582944119067225206408944161017364292404254993007383599648290743636735425769920064603076423047781703218295513026017601336629458339034011426307840187324369682688011107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2391897567864548409819672260960797368974909338485034554432542466283147105013149953363566091638150943221433806302551235942383135142507690807625492618635655925479699417537708032 rfl
  have hInt115 : (11575452713582944119067225206408944161017364292404254993007383599648290743636735425769920064603076423047781703218295513026017601336629458339034011426307840187324369682688011107 : Int) * 1099511627776 < ((3403465370480 : Int)+1) * 3739525298463176416193669664776843218079180078537305491359746718630202336750486817285783755760262625615030086906105926345946698556379814327154339347641139200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347627730598628006373997403816045849104270740052270936927204252347055231737336863922217664122111682393596280603554690403563563413872123519528846729005483274520300582462291967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogK : Rat) * L2.lo))) = N3.frac (3403465370480) 1099511627776 := root129_rdn_cert (3403465370480 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11218575895389529248581008994330529654237540235611916474079240155890607010251460451857351267280787876845090260718317779037840095669139442981463018042923417600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3403465371663 : Int)-1) * 11218575895389529248581008994330529654237540235611916474079240155890607010251460451857351267280787876845090260718317779037840095669139442981463018042923417600000000000000000000 < (34726358152803965897719431991079858667426576170230599024075764973229916612614902435200240413735944850756652765060354636298324793142762760510578527759732104200831954594821619159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578486544902431654223154897334762663107655796899673261651072276685901503468208710655020918053658777115926115754714482044254672172761844610087164555157958788041021868038160383 rfl
  have hInt119 : (34726358152803965897719431991079858667426576170230599024075764973229916612614902435200240413735944850756652765060354636298324793142762760510578527759732104200831954594821619159 : Int) * 1099511627776 ≤ (3403465371663 : Int) * 11218575895389529248581008994330529654237540235611916474079240155890607010251460451857351267280787876845090260718317779037840095669139442981463018042923417600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9640089350487097594357854096995766991129884438712243212428167879204705506783251741202330349227129099729164144963603296993585423496377598371375853487765458811958978131961839616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogUp - q11EdgeS004G012082F02LogDown) / q11EdgeS004G012082F02LogDown)) + ((q11EdgeS004G012082F02LogK : Rat) * L2.hi))) = N3.frac (3403465371663) 1099511627776 := root129_rup_cert (3403465371663 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082F02LogPositive.lo = N3.frac (212716585655) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G012082F02LogPositive.hi = N3.frac (3403465371663) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3403465370480 : Int) * 68719476736 = (212716585655 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogK : Rat) * L2.lo))) = q11EdgeS004G012082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3403465371663 : Int) * 1099511627776 = (3403465371663 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082F02LogY * q11EdgeS004G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F02LogY) * q11EdgeS004G012082F02LogP6) / ((1 : Rat) - (q11EdgeS004G012082F02LogY ^ 2))))) + ((q11EdgeS004G012082F02LogUp - q11EdgeS004G012082F02LogDown) / q11EdgeS004G012082F02LogDown)) + ((q11EdgeS004G012082F02LogK : Rat) * L2.hi))) = q11EdgeS004G012082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082F02LogValue : QI := ⟨((212716585655 : Rat) / 68719476736), ((3403465371663 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F02LogValue_exact : logI q11EdgeS004G012082F02LogArgument = q11EdgeS004G012082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082F02LogArgument q11EdgeS004G012082F02LogK q11EdgeS004G012082F02LogPositive q11EdgeS004G012082F02LogValue q11EdgeS004G012082F02LogK_exact q11EdgeS004G012082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F02LogArgument = N3.frac (682351410954325294474225911066770571570267641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (682351410954325294474225911066770571570267641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682351410954325294474225911066770571570267640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F02LogPositive.lo = N3.frac (212716585655) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G012082F02LogPositive.hi = N3.frac (3403465371663) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082F02LogValue.lo = N3.frac (212716585655) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G012082F02LogValue.hi = N3.frac (3403465371663) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (212716585655 : Int) * 68719476736 = (212716585655 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G012082F02LogPositive.lo = q11EdgeS004G012082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3403465371663 : Int) * 1099511627776 = (3403465371663 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082F02LogPositive.hi = q11EdgeS004G012082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082F02AtanMagnitude : Rat := ((25840801249783243421621 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082F02AtanReduced : Rat := ((3821570583350000000000 : Rat) / 25840801249783243421621)
def q11EdgeS004G012082F02AtanRatio : Rat := ((-10554518916383243421621 : Rat) / 107184775582482973686484)
def q11EdgeS004G012082F02AtanDown : Rat := ((-108269259427 : Rat) / 1099511627776)
def q11EdgeS004G012082F02AtanUp : Rat := ((-54134629713 : Rat) / 549755813888)
def q11EdgeS004G012082F02AtanIndex : Nat := 1
theorem q11EdgeS004G012082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082F02AtanArgument = q11EdgeS004G012082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082F02AtanArgument = N3.frac (25840801249783243421621) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (25840801249783243421621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25840801249783243421621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082F02AtanMagnitude = N3.frac (25840801249783243421621) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25840801249783243421621 : Int) * 3821570583350000000000 = (25840801249783243421621 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082F02AtanArgument = q11EdgeS004G012082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082F02AtanMagnitude = q11EdgeS004G012082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G012082F02AtanMagnitude = N3.frac (25840801249783243421621) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (25840801249783243421621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22019230666433243421620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (25840801249783243421621 : Int) = (3821570583350000000000 : Int) * 1 * (25840801249783243421621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082F02AtanMagnitude) = N3.frac (3821570583350000000000) (25840801249783243421621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082F02AtanReduced = N3.frac (3821570583350000000000) (25840801249783243421621) := rfl
  have hInt14 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 25840801249783243421621 = (3821570583350000000000 : Int) * 25840801249783243421621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082F02AtanMagnitude) = q11EdgeS004G012082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082F02AtanIndex_exact : atIdx q11EdgeS004G012082F02AtanReduced = q11EdgeS004G012082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G012082F02AtanReduced = N3.frac (3821570583350000000000) (25840801249783243421621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (25840801249783243421621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25840801249783243421620 rfl
  have hInt12 : (1 : Int) * 25840801249783243421621 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4731763417016756578379 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (25840801249783243421621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25840801249783243421620 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3821570583350000000000 : Int) * 8 < (3 : Int) * 25840801249783243421621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46949839082549730264862 rfl
  have hBridge25 : q11EdgeS004G012082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G012082F02AtanIndex]
theorem q11EdgeS004G012082F02AtanRatio_exact : (q11EdgeS004G012082F02AtanReduced - (q11EdgeS004G012082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082F02AtanReduced * ((q11EdgeS004G012082F02AtanIndex : Rat) / 4)) = q11EdgeS004G012082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G012082F02AtanReduced = N3.frac (3821570583350000000000) (25840801249783243421621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G012082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G012082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103363204999132973686484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 4 - (1 : Int) * 25840801249783243421621) * (103363204999132973686484 : Int) = (-10554518916383243421621 : Int) * 25840801249783243421621 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082F02AtanReduced - ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10554518916383243421621) (103363204999132973686484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (25840801249783243421621 : Int) = (955392645837500000000 : Int) * 25840801249783243421621 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082F02AtanReduced * ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (955392645837500000000) (25840801249783243421621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 25840801249783243421621 + (955392645837500000000 : Int) * 1) * (25840801249783243421621 : Int) = (26796193895620743421621 : Int) * 1 * 25840801249783243421621 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082F02AtanReduced * ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26796193895620743421621) (25840801249783243421621) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (103363204999132973686484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25840801249783243421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107184775582482973686484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26796193895620743421621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10554518916383243421621 : Int) * 25840801249783243421621 * (107184775582482973686484 : Int) = (-10554518916383243421621 : Int) * 103363204999132973686484 * (26796193895620743421621 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F02AtanReduced - ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F02AtanReduced * ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10554518916383243421621) (107184775582482973686484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082F02AtanRatio = N3.frac (-10554518916383243421621) (107184775582482973686484) := rfl
  have hInt35 : (107184775582482973686484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (107184775582482973686484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10554518916383243421621 : Int) * 107184775582482973686484 = (-10554518916383243421621 : Int) * 107184775582482973686484 := rfl
  have hBridge38 : ((q11EdgeS004G012082F02AtanReduced - ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F02AtanReduced * ((q11EdgeS004G012082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082F02AtanDown_exact : rdn q11EdgeS004G012082F02AtanRatio = q11EdgeS004G012082F02AtanDown := by
  have hBridge1 : q11EdgeS004G012082F02AtanRatio = N3.frac (-10554518916383243421621) (107184775582482973686484) := rfl
  have hInt2 : 0 < (107184775582482973686484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108269259427 : Int) * 107184775582482973686484 ≤ (-10554518916383243421621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19500505715401176939772 rfl
  have hInt4 : (-10554518916383243421621 : Int) * 1099511627776 < ((-108269259427 : Int)+1) * 107184775582482973686484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87684269867081796746711 rfl
  have hBridge5 : (rdn q11EdgeS004G012082F02AtanRatio) = N3.frac (-108269259427) 1099511627776 := root129_rdn_cert (-108269259427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108269259427 : Int) * 1099511627776 = (-108269259427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082F02AtanRatio) = q11EdgeS004G012082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082F02AtanUp_exact : rup q11EdgeS004G012082F02AtanRatio = q11EdgeS004G012082F02AtanUp := by
  have hBridge1 : q11EdgeS004G012082F02AtanRatio = N3.frac (-10554518916383243421621) (107184775582482973686484) := rfl
  have hInt2 : 0 < (107184775582482973686484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108269259426 : Int)-1) * 107184775582482973686484 < (-10554518916383243421621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19500505715401176939771 rfl
  have hInt4 : (-10554518916383243421621 : Int) * 1099511627776 ≤ (-108269259426 : Int) * 107184775582482973686484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87684269867081796746712 rfl
  have hBridge5 : (rup q11EdgeS004G012082F02AtanRatio) = N3.frac (-108269259426) 1099511627776 := root129_rup_cert (-108269259426 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F02AtanUp = N3.frac (-54134629713) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108269259426 : Int) * 549755813888 = (-54134629713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082F02AtanRatio) = q11EdgeS004G012082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082F02AtanH0 : Rat := ((1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G012082F02AtanH1 : Rat := ((350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G012082F02AtanH2 : Rat := ((173715441964692865865144343966571662067421608339475027720287969892664476059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G012082F02AtanH3 : Rat := ((143606128134649286705788241254538866284718516953199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G012082F02AtanH4 : Rat := ((13192683922929081666452975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G012082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F02AtanP1 : Rat := ((11722232536871028368329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G012082F02AtanP2 : Rat := ((137410735648477785454769081923121880090252241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G012082F02AtanP3 : Rat := ((1610760596333970004393902847663339596146419616529924376736265675289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G012082F02AtanP4 : Rat := ((18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G012082F02AtanP5 : Rat := ((221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G012082F02AtanP6 : Rat := ((2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G012082F02AtanH6_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 6 0 = q11EdgeS004G012082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082F02AtanH5_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 5 1 = q11EdgeS004G012082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11722232536871028368329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH6)) = q11EdgeS004G012082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F02AtanDown ^ 2) 5 0 q11EdgeS004G012082F02AtanH6 q11EdgeS004G012082F02AtanH5 q11EdgeS004G012082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e92877ce930a687b : q11EdgeS004G012082F02AtanH4 = N3.frac (13192683922929081666452975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanH4_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 4 2 = q11EdgeS004G012082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH4 = N3.frac (13192683922929081666452975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e92877ce930a687b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11722232536871028368329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11722232536871028368329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH5) = N3.frac (-11722232536871028368329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11722232536871028368329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192683922929081666452975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH5)) = N3.frac (13192683922929081666452975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192683922929081666452975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192683922929081666452975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH5)) = q11EdgeS004G012082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F02AtanDown ^ 2) 4 1 q11EdgeS004G012082F02AtanH5 q11EdgeS004G012082F02AtanH4 q11EdgeS004G012082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18a1958d318058a7 : q11EdgeS004G012082F02AtanH3 = N3.frac (143606128134649286705788241254538866284718516953199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanH3_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 3 3 = q11EdgeS004G012082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH3 = N3.frac (143606128134649286705788241254538866284718516953199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18a1958d318058a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F02AtanH4 = N3.frac (13192683922929081666452975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e92877ce930a687b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11722232536871028368329 : Int) * (13192683922929081666452975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-154647708730014599482365312053307523031257828775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH4) = N3.frac (-154647708730014599482365312053307523031257828775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-154647708730014599482365312053307523031257828775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143606128134649286705788241254538866284718516953199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH4)) = N3.frac (143606128134649286705788241254538866284718516953199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143606128134649286705788241254538866284718516953199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143606128134649286705788241254538866284718516953199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH4)) = q11EdgeS004G012082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F02AtanDown ^ 2) 3 2 q11EdgeS004G012082F02AtanH4 q11EdgeS004G012082F02AtanH3 q11EdgeS004G012082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e56ba42c2719b4bb : q11EdgeS004G012082F02AtanH2 = N3.frac (173715441964692865865144343966571662067421608339475027720287969892664476059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanH2_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 2 4 = q11EdgeS004G012082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH2 = N3.frac (173715441964692865865144343966571662067421608339475027720287969892664476059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e56ba42c2719b4bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F02AtanH3 = N3.frac (143606128134649286705788241254538866284718516953199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_18a1958d318058a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11722232536871028368329 : Int) * (143606128134649286705788241254538866284718516953199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-240483489673436552720421721395454199899859490242249826750208807060976353 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH3) = N3.frac (-240483489673436552720421721395454199899859490242249826750208807060976353) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-240483489673436552720421721395454199899859490242249826750208807060976353 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173715441964692865865144343966571662067421608339475027720287969892664476059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH3)) = N3.frac (173715441964692865865144343966571662067421608339475027720287969892664476059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173715441964692865865144343966571662067421608339475027720287969892664476059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173715441964692865865144343966571662067421608339475027720287969892664476059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH3)) = q11EdgeS004G012082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F02AtanDown ^ 2) 2 3 q11EdgeS004G012082F02AtanH3 q11EdgeS004G012082F02AtanH2 q11EdgeS004G012082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f181b6564453ee26 : q11EdgeS004G012082F02AtanH1 = N3.frac (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanH1_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 1 5 = q11EdgeS004G012082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH1 = N3.frac (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f181b6564453ee26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F02AtanH2 = N3.frac (173715441964692865865144343966571662067421608339475027720287969892664476059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e56ba42c2719b4bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11722232536871028368329 : Int) * (173715441964692865865144343966571662067421608339475027720287969892664476059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2036332805955453553459536338163465172341592653437078929402311380480824424015818271471932454335411 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH2) = N3.frac (-2036332805955453553459536338163465172341592653437078929402311380480824424015818271471932454335411) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2036332805955453553459536338163465172341592653437078929402311380480824424015818271471932454335411 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH2)) = N3.frac (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH2)) = q11EdgeS004G012082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F02AtanDown ^ 2) 1 4 q11EdgeS004G012082F02AtanH2 q11EdgeS004G012082F02AtanH1 q11EdgeS004G012082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd00d3ae1d6d3a46 : q11EdgeS004G012082F02AtanH0 = N3.frac (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanH0_exact : hsum (-q11EdgeS004G012082F02AtanDown ^ 2) 0 6 = q11EdgeS004G012082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge8 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (-11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F02AtanH0 = N3.frac (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd00d3ae1d6d3a46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F02AtanH1 = N3.frac (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f181b6564453ee26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11722232536871028368329 : Int) * (350401528120994710041719045179812633737104653535410628111859553910185430329789872482316811890199629 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4107488193909252806034143140353732637018155470883768256886697890935699718541422680449490797988791140165294953153951149941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH1) = N3.frac (-4107488193909252806034143140353732637018155470883768256886697890935699718541422680449490797988791140165294953153951149941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4107488193909252806034143140353732637018155470883768256886697890935699718541422680449490797988791140165294953153951149941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH1)) = N3.frac (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F02AtanDown ^ 2)) * q11EdgeS004G012082F02AtanH1)) = q11EdgeS004G012082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F02AtanDown ^ 2) 0 5 q11EdgeS004G012082F02AtanH1 q11EdgeS004G012082F02AtanH0 q11EdgeS004G012082F02AtanH1_exact hBridge33
theorem q11EdgeS004G012082F02AtanP0_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5774b1d26c9753ac : q11EdgeS004G012082F02AtanP1 = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanP1_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP1 = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5774b1d26c9753ac
  have hBridge2 : q11EdgeS004G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge10 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11722232536871028368329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02AtanP0 * (q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11722232536871028368329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11722232536871028368329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F02AtanP0 * (q11EdgeS004G012082F02AtanDown ^ 2)) = q11EdgeS004G012082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02AtanDown ^ 2) 0 q11EdgeS004G012082F02AtanP0 q11EdgeS004G012082F02AtanP1 q11EdgeS004G012082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_717ada8fd21f2bce : q11EdgeS004G012082F02AtanP2 = N3.frac (137410735648477785454769081923121880090252241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanP2_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP2 = N3.frac (137410735648477785454769081923121880090252241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_717ada8fd21f2bce
  have hBridge2 : q11EdgeS004G012082F02AtanP1 = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5774b1d26c9753ac
  have hBridge3 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge10 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11722232536871028368329 : Int) * (11722232536871028368329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (137410735648477785454769081923121880090252241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02AtanP1 * (q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (137410735648477785454769081923121880090252241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137410735648477785454769081923121880090252241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (137410735648477785454769081923121880090252241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F02AtanP1 * (q11EdgeS004G012082F02AtanDown ^ 2)) = q11EdgeS004G012082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02AtanDown ^ 2) 1 q11EdgeS004G012082F02AtanP1 q11EdgeS004G012082F02AtanP2 q11EdgeS004G012082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3c3897bc2ae224d : q11EdgeS004G012082F02AtanP3 = N3.frac (1610760596333970004393902847663339596146419616529924376736265675289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanP3_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP3 = N3.frac (1610760596333970004393902847663339596146419616529924376736265675289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3c3897bc2ae224d
  have hBridge2 : q11EdgeS004G012082F02AtanP2 = N3.frac (137410735648477785454769081923121880090252241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_717ada8fd21f2bce
  have hBridge3 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge10 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137410735648477785454769081923121880090252241 : Int) * (11722232536871028368329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1610760596333970004393902847663339596146419616529924376736265675289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02AtanP2 * (q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (1610760596333970004393902847663339596146419616529924376736265675289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1610760596333970004393902847663339596146419616529924376736265675289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1610760596333970004393902847663339596146419616529924376736265675289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F02AtanP2 * (q11EdgeS004G012082F02AtanDown ^ 2)) = q11EdgeS004G012082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02AtanDown ^ 2) 2 q11EdgeS004G012082F02AtanP2 q11EdgeS004G012082F02AtanP3 q11EdgeS004G012082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3943153361b657e : q11EdgeS004G012082F02AtanP4 = N3.frac (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanP4_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP4 = N3.frac (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3943153361b657e
  have hBridge2 : q11EdgeS004G012082F02AtanP3 = N3.frac (1610760596333970004393902847663339596146419616529924376736265675289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3c3897bc2ae224d
  have hBridge3 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge10 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1610760596333970004393902847663339596146419616529924376736265675289 : Int) * (11722232536871028368329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02AtanP3 * (q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F02AtanP3 * (q11EdgeS004G012082F02AtanDown ^ 2)) = q11EdgeS004G012082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02AtanDown ^ 2) 3 q11EdgeS004G012082F02AtanP3 q11EdgeS004G012082F02AtanP4 q11EdgeS004G012082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c25b91aa3884de6b : q11EdgeS004G012082F02AtanP5 = N3.frac (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanP5_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP5 = N3.frac (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c25b91aa3884de6b
  have hBridge2 : q11EdgeS004G012082F02AtanP4 = N3.frac (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3943153361b657e
  have hBridge3 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge10 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18881710271455843681547695832984301146361005587538156641358792896883078780411627005522081 : Int) * (11722232536871028368329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02AtanP4 * (q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F02AtanP4 * (q11EdgeS004G012082F02AtanDown ^ 2)) = q11EdgeS004G012082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02AtanDown ^ 2) 4 q11EdgeS004G012082F02AtanP4 q11EdgeS004G012082F02AtanP5 q11EdgeS004G012082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df69249c78714c9b : q11EdgeS004G012082F02AtanP6 = N3.frac (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanP6_exact : (q11EdgeS004G012082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G012082F02AtanP6 = N3.frac (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df69249c78714c9b
  have hBridge2 : q11EdgeS004G012082F02AtanP5 = N3.frac (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c25b91aa3884de6b
  have hBridge3 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108269259427 : Int) * (-108269259427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11722232536871028368329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F02AtanDown ^ 2) = (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanDown) := pow_two q11EdgeS004G012082F02AtanDown
  have hBridge10 : (q11EdgeS004G012082F02AtanDown ^ 2) = N3.frac (11722232536871028368329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221335798495831588180175526114550770661888986026104766835705537900879683282021476816819092322227466486210572649 : Int) * (11722232536871028368329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F02AtanP5 * (q11EdgeS004G012082F02AtanDown ^ 2)) = N3.frac (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F02AtanP5 * (q11EdgeS004G012082F02AtanDown ^ 2)) = q11EdgeS004G012082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F02AtanDown ^ 2) 5 q11EdgeS004G012082F02AtanP5 q11EdgeS004G012082F02AtanP6 q11EdgeS004G012082F02AtanP5_exact hBridge19
def q11EdgeS004G012082F02AtanSeries : QI := ⟨((-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869 : Rat) / (6435 * 2 ^ 520)), ((-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G012082F02AtanShifted : QI := ⟨((309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307 : Rat) / (613689422607421875 * 2 ^ 520)), ((309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G012082F02AtanPositive : QI := ⟨((2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411 : Rat) / (613689422607421875 * 2 ^ 520)), ((2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G012082F02AtanValue : QI := ⟨((391418319509 : Rat) / 274877906944), ((782836639019 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_89422d17aeea18e8 : q11EdgeS004G012082F02AtanSeries.lo = N3.frac (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9e874fa54c47a9d : q11EdgeS004G012082F02AtanSeries.hi = N3.frac (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanSeries_exact : atser q11EdgeS004G012082F02AtanRatio = q11EdgeS004G012082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082F02AtanRatio q11EdgeS004G012082F02AtanDown q11EdgeS004G012082F02AtanUp q11EdgeS004G012082F02AtanH0 q11EdgeS004G012082F02AtanP6 q11EdgeS004G012082F02AtanSeries
    q11EdgeS004G012082F02AtanDown_exact q11EdgeS004G012082F02AtanUp_exact q11EdgeS004G012082F02AtanH0_exact q11EdgeS004G012082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F02AtanDown = N3.frac (-108269259427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082F02AtanUp = N3.frac (-54134629713) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082F02AtanH0 = N3.frac (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd00d3ae1d6d3a46
  have hBridge7 : q11EdgeS004G012082F02AtanP6 = N3.frac (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df69249c78714c9b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-108269259427 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108269259426 rfl
  have hBridge11 : q11EdgeS004G012082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-108269259427 : Int) * (1274106201459110499073645847001137145156186211979581870594289683596684873179794968661224959075679435420606775173356058071179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-137946534863325960556864005387687267532921281418737764774359092418119220971469815876651499969772194919842567802997949949550556382754433 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanH0) = N3.frac (-137946534863325960556864005387687267532921281418737764774359092418119220971469815876651499969772194919842567802997949949550556382754433) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082F02AtanDown) = N3.frac (108269259427) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-108269259427) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (108269259427 : Int) * (2594549698702166662758827103171459677853045614129709289989455539753586553485199917655771942538091438446911771685571033936767185233521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) = N3.frac (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) / (13 : Rat)) = N3.frac (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-137946534863325960556864005387687267532921281418737764774359092418119220971469815876651499969772194919842567802997949949550556382754433 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanH0) - (((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) / (13 : Rat))) = N3.frac (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-137946534863325960556864005387687267532921281418737764774359092418119220971469815876651499969772194919842567802997949949550556382754433 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (280909974425029567617226271167509662323741241978274031945960335928063374212987920889631810130604358778656292575605283345936467491748648725652467 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2167972660394237562050946302603180327822795709014465487979880433445295261802474321198530582830430728197964118129582701330868279331257052300370518567973176245539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanH0) + (((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) / (13 : Rat))) = N3.frac (-2167972660394237562050946302603180327822795709014465487979880433445295261802474321198530582830430728197964118129582701330868279331257052300370518567973176245539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54134629713 : Int) * 1099511627776 - (-108269259427 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G012082F02AtanUp - q11EdgeS004G012082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2167972660394237562050946302603180327822795709014465487979880433445295261802474321198530582830430728197964118129582701330868279331257052300370518567973176245539 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanH0) + (((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F02AtanUp - q11EdgeS004G012082F02AtanDown)) = N3.frac (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082F02AtanSeries.lo = N3.frac (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89422d17aeea18e8
  have hBridge53 : q11EdgeS004G012082F02AtanSeries.hi = N3.frac (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9e874fa54c47a9d
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanH0) - (((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) / (13 : Rat))) = q11EdgeS004G012082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082F02AtanDown * q11EdgeS004G012082F02AtanH0) + (((-q11EdgeS004G012082F02AtanDown) * q11EdgeS004G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F02AtanUp - q11EdgeS004G012082F02AtanDown)) = q11EdgeS004G012082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_37f3b5475ad8b43f : q11EdgeS004G012082F02AtanShifted.lo = N3.frac (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a893bb4b38c02a6b : q11EdgeS004G012082F02AtanShifted.hi = N3.frac (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanShifted_exact : atanS q11EdgeS004G012082F02AtanReduced = q11EdgeS004G012082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082F02AtanReduced q11EdgeS004G012082F02AtanRatio q11EdgeS004G012082F02AtanIndex q11EdgeS004G012082F02AtanSeries q11EdgeS004G012082F02AtanShifted
    q11EdgeS004G012082F02AtanIndex_exact q11EdgeS004G012082F02AtanRatio_exact q11EdgeS004G012082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082F02AtanSeries.lo = N3.frac (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89422d17aeea18e8
  have hBridge9 : q11EdgeS004G012082F02AtanSeries.hi = N3.frac (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9e874fa54c47a9d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2167972660394515662925627081875121381831251543580165991809438924736921762535043103939001440872111463689993416444773571060518128561769529403187349730211572187869 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G012082F02AtanSeries.lo) = N3.frac (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2167972660374149110129662892594239749649076683836973258931831344089516586767285054059225391064956558424750547295169215029102027712924844576874298452027198962979 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G012082F02AtanSeries.hi) = N3.frac (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082F02AtanShifted.lo = N3.frac (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37f3b5475ad8b43f
  have hBridge21 : q11EdgeS004G012082F02AtanShifted.hi = N3.frac (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a893bb4b38c02a6b
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G012082F02AtanSeries.lo) = q11EdgeS004G012082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G012082F02AtanSeries.hi) = q11EdgeS004G012082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_72bd98cade6190c8 : q11EdgeS004G012082F02AtanPositive.lo = N3.frac (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31f29222d9a00a23 : q11EdgeS004G012082F02AtanPositive.hi = N3.frac (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F02AtanPositive_exact : atanP q11EdgeS004G012082F02AtanMagnitude = q11EdgeS004G012082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082F02AtanMagnitude q11EdgeS004G012082F02AtanReduced q11EdgeS004G012082F02AtanShifted q11EdgeS004G012082F02AtanPositive
    q11EdgeS004G012082F02AtanReduced_exact q11EdgeS004G012082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F02AtanMagnitude = N3.frac (25840801249783243421621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (25840801249783243421621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22019230666433243421620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082F02AtanShifted.lo = N3.frac (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37f3b5475ad8b43f
  have hBridge24 : q11EdgeS004G012082F02AtanShifted.hi = N3.frac (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a893bb4b38c02a6b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (309275650714810125747696603003044346053885145008649793350933315646674641642802232151340438768132836554014138315959515328604855513418596752061753462120530686233576894603643469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F02AtanShifted.hi) = N3.frac (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (309275650712867819911959454506052034032812433885633293046640980441231512477418757587776613142492079759976172499722941528260864938329250424491607733917467691484134424810960307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F02AtanShifted.lo) = N3.frac (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082F02AtanPositive.lo = N3.frac (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72bd98cade6190c8
  have hBridge46 : q11EdgeS004G012082F02AtanPositive.hi = N3.frac (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f29222d9a00a23
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F02AtanShifted.hi) = q11EdgeS004G012082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F02AtanShifted.lo) = q11EdgeS004G012082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082F02AtanValue_exact : atanI q11EdgeS004G012082F02AtanArgument = q11EdgeS004G012082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082F02AtanArgument q11EdgeS004G012082F02AtanMagnitude q11EdgeS004G012082F02AtanPositive q11EdgeS004G012082F02AtanValue
    q11EdgeS004G012082F02AtanMagnitude_exact q11EdgeS004G012082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F02AtanArgument = N3.frac (25840801249783243421621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (25840801249783243421621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25840801249783243421621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F02AtanPositive.lo = N3.frac (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72bd98cade6190c8
  have hBridge10 : q11EdgeS004G012082F02AtanPositive.hi = N3.frac (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f29222d9a00a23
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1565673278036 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1437999527351114321145763615177631208640359358766207558247194782163859003142894303195097007851694521635636408925144088994273791669936057499866085795026595210422456737842855936 rfl
  have hInt13 : (2999491917636689435677013200977726862078890971267339714918749873877984951812155146792746125188993927944082551112305212444285032409400274020381642534824461334264268781417215411 : Int) * 1099511627776 < ((1565673278036 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 668427328830052972207723954730928845811049797862504633785303213206003094843513772872287296560024803490959172310940816700157512917341192929950821708736860789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G012082F02AtanPositive.lo) = N3.frac (1565673278036) 1099511627776 := root129_rdn_cert (1565673278036 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1565673278038 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1467160533840327351747112365070746293493960735747360550220836524421146177694109253094212587262400889094575643514331113226614808392255520334974170516799888516188161206206332927 rfl
  have hInt17 : (2999491917638631741523282483755625010566731120239899015495299254866571641937701111333159261304566725118457438450600382870262000890670044876423944785963910581162795788728715853 : Int) * 1099511627776 ≤ (1565673278038 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 639266322340839941606375204837813760957448420881351641811661470948715920292298822973171717149318436032019937721753792467816496195021730094842736986963567483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G012082F02AtanPositive.hi) = N3.frac (1565673278038) 1099511627776 := root129_rup_cert (1565673278038 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082F02AtanValue.lo = N3.frac (391418319509) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G012082F02AtanValue.hi = N3.frac (782836639019) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565673278036 : Int) * 274877906944 = (391418319509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082F02AtanPositive.lo) = q11EdgeS004G012082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565673278038 : Int) * 549755813888 = (782836639019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082F02AtanPositive.hi) = q11EdgeS004G012082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082F02 : EV := ⟨⟨((969285010987 : Rat) / 274877906944), ((3877140046701 : Rat) / 1099511627776)⟩, ⟨((212716585655 : Rat) / 137438953472), ((3403465371663 : Rat) / 2199023255552)⟩, ⟨((391418319509 : Rat) / 274877906944), ((782836639019 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G012082F02AtU_exact : edge q11EdgeS004G012082F02U q11EdgeS004G012082Y = q11EdgeS004G012082F02 := by
  refine q11Edge082_exact q11EdgeS004G012082F02U q11EdgeS004G012082Y q11EdgeS004G012082F02LogArgument q11EdgeS004G012082F02AtanArgument q11EdgeS004G012082F02LogValue q11EdgeS004G012082F02AtanValue q11EdgeS004G012082F02
    q11EdgeS004G012082F02LogArgument_exact q11EdgeS004G012082F02AtanArgument_exact q11EdgeS004G012082F02LogValue_exact q11EdgeS004G012082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F02U = N3.frac (25840801249783243421621) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (25840801249783243421621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25840801249783243421621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082F02LogValue.lo = N3.frac (212716585655) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G012082F02LogValue.hi = N3.frac (3403465371663) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (212716585655 : Int) * (137438953472 : Int) = (212716585655 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) = N3.frac (212716585655) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3403465371663 : Int) * (2199023255552 : Int) = (3403465371663 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) = N3.frac (3403465371663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082F02AtanValue.lo = N3.frac (391418319509) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G012082F02AtanValue.hi = N3.frac (782836639019) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((212716585655 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (75277632183 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) - (1 : Rat)) = N3.frac (75277632183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25840801249783243421621 : Int) * (75277632183 : Int) * (763746079843213312924256829440000 : Int) = (1945234331795189706769540027628643 : Int) * 5556984104937970645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) - (1 : Rat))) = N3.frac (1945234331795189706769540027628643) (763746079843213312924256829440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (391418319509 : Int) * (2386706499510041602888302592 : Int) = (2337238649406071586836171875 : Int) * 1111396820987594129 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.lo) = N3.frac (2337238649406071586836171875) (2386706499510041602888302592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1945234331795189706769540027628643 : Int) * 2386706499510041602888302592 + (2337238649406071586836171875 : Int) * 763746079843213312924256829440000) * (763746079843213312924256829440000 : Int) = (2693150699605132614557115027628643 : Int) * 763746079843213312924256829440000 * 2386706499510041602888302592 := rfl
  have hBridge57 : ((q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.lo)) = N3.frac (2693150699605132614557115027628643) (763746079843213312924256829440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3403465371663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1204442116111 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) - (1 : Rat)) = N3.frac (1204442116111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25840801249783243421621 : Int) * (1204442116111 : Int) * (12219937277491413006788109271040000 : Int) = (31123749339292703186806217409835931 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) - (1 : Rat))) = N3.frac (31123749339292703186806217409835931) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (782836639019 : Int) * (4773412999020083205776605184 : Int) = (4674477298818114377708828125 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.hi) = N3.frac (4674477298818114377708828125) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31123749339292703186806217409835931 : Int) * 4773412999020083205776605184 + (4674477298818114377708828125 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (43090411224267075993740817409835931 : Int) * 12219937277491413006788109271040000 * 4773412999020083205776605184 := rfl
  have hBridge77 : ((q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.hi)) = N3.frac (43090411224267075993740817409835931) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (763746079843213312924256829440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3877140043948 : Int) * 763746079843213312924256829440000 ≤ (2693150699605132614557115027628643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483780455348537260199737942867968 rfl
  have hInt80 : (2693150699605132614557115027628643 : Int) * 1099511627776 < ((3877140043948 : Int)+1) * 763746079843213312924256829440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279965624494676052724518886572031 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.lo))) = N3.frac (3877140043948) 1099511627776 := root129_rdn_cert (3877140043948 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3877140046701 : Int)-1) * 12219937277491413006788109271040000 < (43090411224267075993740817409835931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6985834454421541616776049334419455 rfl
  have hInt84 : (43090411224267075993740817409835931 : Int) * 1099511627776 ≤ (3877140046701 : Int) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5234102823069871390012059936620544 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.hi))) = N3.frac (3877140046701) 1099511627776 := root129_rup_cert (3877140046701 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082F02.g.lo = N3.frac (969285010987) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3877140043948 : Int) * 274877906944 = (969285010987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.lo))) = q11EdgeS004G012082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082F02.g.hi = N3.frac (3877140046701) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3877140046701 : Int) * 1099511627776 = (3877140046701 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F02AtanValue.hi))) = q11EdgeS004G012082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082F02.l.lo = N3.frac (212716585655) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (212716585655 : Int) * 137438953472 = (212716585655 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.lo) = q11EdgeS004G012082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082F02.l.hi = N3.frac (3403465371663) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3403465371663 : Int) * 2199023255552 = (3403465371663 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F02LogValue.hi) = q11EdgeS004G012082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082F02.a.lo = N3.frac (391418319509) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (391418319509 : Int) * 274877906944 = (391418319509 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G012082F02AtanValue.lo = q11EdgeS004G012082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082F02.a.hi = N3.frac (782836639019) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (782836639019 : Int) * 549755813888 = (782836639019 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G012082F02AtanValue.hi = q11EdgeS004G012082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082F02_exact : edge (q11EdgeS004G012082X + frequencyEdge 2) q11EdgeS004G012082Y = q11EdgeS004G012082F02 := by
  rw [q11EdgeS004G012082F02U_exact]
  exact q11EdgeS004G012082F02AtU_exact

end Li2Lean.P0.Q11Data
end
