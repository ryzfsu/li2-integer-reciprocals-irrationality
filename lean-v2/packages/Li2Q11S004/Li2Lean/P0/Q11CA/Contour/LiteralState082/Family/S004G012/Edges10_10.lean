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
def q11EdgeS004G012082F01U : Rat := ((20283817144845272776621 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082F01LogArgument : Rat := ((426037639689045092909500030447744574964177641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082F01AtanArgument : Rat := ((20283817144845272776621 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082F01U_exact : q11EdgeS004G012082X + frequencyEdge 1 = q11EdgeS004G012082F01U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 2 + (3 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (20283817144845272776621 : Int) * 5556984104937970645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G012082X + frequencyEdge 1) = N3.frac (20283817144845272776621) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082F01U = N3.frac (20283817144845272776621) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20283817144845272776621 : Int) * 5556984104937970645000 = (20283817144845272776621 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X + frequencyEdge 1) = q11EdgeS004G012082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082F01LogArgument_exact : q11EdgeS004G012082F01U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082F01LogArgument := by
  have hBridge1 : q11EdgeS004G012082F01U = N3.frac (20283817144845272776621) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20283817144845272776621 : Int) * (20283817144845272776621 : Int) * (30880072342533258745447043090881716025000000 : Int) = (411433237965519033612277530447744574964177641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082F01U * q11EdgeS004G012082F01U) = N3.frac (411433237965519033612277530447744574964177641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01U ^ 2) = (q11EdgeS004G012082F01U * q11EdgeS004G012082F01U) := pow_two q11EdgeS004G012082F01U
  have hBridge8 : (q11EdgeS004G012082F01U ^ 2) = N3.frac (411433237965519033612277530447744574964177641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((411433237965519033612277530447744574964177641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (426037639689045092909500030447744574964177641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082F01U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (426037639689045092909500030447744574964177641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082F01LogArgument = N3.frac (426037639689045092909500030447744574964177641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426037639689045092909500030447744574964177641 : Int) * 30880072342533258745447043090881716025000000 = (426037639689045092909500030447744574964177641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082F01U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082F01AtanArgument_exact : q11EdgeS004G012082F01U / q11EdgeS004G012082Y = q11EdgeS004G012082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G012082F01U = N3.frac (20283817144845272776621) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20283817144845272776621 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (20283817144845272776621 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082F01U / q11EdgeS004G012082Y) = N3.frac (20283817144845272776621) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082F01AtanArgument = N3.frac (20283817144845272776621) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20283817144845272776621 : Int) * 3821570583350000000000 = (20283817144845272776621 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082F01U / q11EdgeS004G012082Y) = q11EdgeS004G012082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082F01LogK : Int := 4
def q11EdgeS004G012082F01LogDown : Rat := ((474044933323 : Rat) / 549755813888)
def q11EdgeS004G012082F01LogUp : Rat := ((948089866647 : Rat) / 1099511627776)
def q11EdgeS004G012082F01LogY : Rat := ((-75710880565 : Rat) / 1023800747211)
theorem q11EdgeS004G012082F01LogK_exact : logRed q11EdgeS004G012082F01LogArgument = q11EdgeS004G012082F01LogK := by
  have hBridge1 : q11EdgeS004G012082F01LogArgument = N3.frac (426037639689045092909500030447744574964177641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (909470507423966246352511112586369009807961 : Int) * 426037639689045092909500030447744574964177641 + (-12547531108468854026778345313640363762250868 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082F01LogArgument.num = (426037639689045092909500030447744574964177641 : Int) ∧ q11EdgeS004G012082F01LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (909470507423966246352511112586369009807961) (-12547531108468854026778345313640363762250868) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 426037639689045092909500030447744574964177641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (426037639689045092909500030447744574964177641 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 426037639689045092909500030447744574964177641 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (426037639689045092909500030447744574964177641 : Int) * 1 * (494081157480532139927152689454107456400000000 : Int) = (426037639689045092909500030447744574964177641 : Int) * 30880072342533258745447043090881716025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082F01LogArgument / pow2z (4 : Int)) = N3.frac (426037639689045092909500030447744574964177641) (494081157480532139927152689454107456400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (494081157480532139927152689454107456400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494081157480532139927152689454107456399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (426037639689045092909500030447744574964177641 : Int) * 3 ≤ (4 : Int) * 494081157480532139927152689454107456400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698211710854993280980110666473196100707467077 rfl
  have hBridge42 : (q11EdgeS004G012082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (494081157480532139927152689454107456400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494081157480532139927152689454107456399999999 rfl
  have hInt45 : (2 : Int) * 494081157480532139927152689454107456400000000 ≤ (426037639689045092909500030447744574964177641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289950604106070998874194712435018812092532923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G012082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 426037639689045092909500030447744574964177641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G012082F01LogDown_exact : rdn (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK) = q11EdgeS004G012082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogArgument = N3.frac (426037639689045092909500030447744574964177641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (494081157480532139927152689454107456400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426037639689045092909500030447744574964177641 : Int) * 1 * (494081157480532139927152689454107456400000000 : Int) = (426037639689045092909500030447744574964177641 : Int) * 30880072342533258745447043090881716025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK) = N3.frac (426037639689045092909500030447744574964177641) (494081157480532139927152689454107456400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (494081157480532139927152689454107456400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (948089866646 : Int) * 494081157480532139927152689454107456400000000 ≤ (426037639689045092909500030447744574964177641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327910695338328832896210851505955710733756416 rfl
  have hInt18 : (426037639689045092909500030447744574964177641 : Int) * 1099511627776 < ((948089866646 : Int)+1) * 494081157480532139927152689454107456400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166170462142203307030941837948151745666243583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK)) = N3.frac (948089866646) 1099511627776 := root129_rdn_cert (948089866646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F01LogDown = N3.frac (474044933323) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (948089866646 : Int) * 549755813888 = (474044933323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK)) = q11EdgeS004G012082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F01LogUp_exact : rup (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK) = q11EdgeS004G012082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogArgument = N3.frac (426037639689045092909500030447744574964177641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (494081157480532139927152689454107456400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426037639689045092909500030447744574964177641 : Int) * 1 * (494081157480532139927152689454107456400000000 : Int) = (426037639689045092909500030447744574964177641 : Int) * 30880072342533258745447043090881716025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK) = N3.frac (426037639689045092909500030447744574964177641) (494081157480532139927152689454107456400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (494081157480532139927152689454107456400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((948089866647 : Int)-1) * 494081157480532139927152689454107456400000000 < (426037639689045092909500030447744574964177641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327910695338328832896210851505955710733756415 rfl
  have hInt18 : (426037639689045092909500030447744574964177641 : Int) * 1099511627776 ≤ (948089866647 : Int) * 494081157480532139927152689454107456400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166170462142203307030941837948151745666243584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK)) = N3.frac (948089866647) 1099511627776 := root129_rup_cert (948089866647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F01LogUp = N3.frac (948089866647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (948089866647 : Int) * 1099511627776 = (948089866647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082F01LogArgument / pow2z q11EdgeS004G012082F01LogK)) = q11EdgeS004G012082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F01LogY_exact : logCoordinate q11EdgeS004G012082F01LogDown = q11EdgeS004G012082F01LogY := by
  have hBridge1 : q11EdgeS004G012082F01LogDown = N3.frac (474044933323) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((474044933323 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-75710880565 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082F01LogDown - (1 : Rat)) = N3.frac (-75710880565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((474044933323 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1023800747211 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082F01LogDown + (1 : Rat)) = N3.frac (1023800747211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-75710880565 : Int) * 549755813888 * (1023800747211 : Int) = (-75710880565 : Int) * 549755813888 * (1023800747211 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082F01LogDown - (1 : Rat)) / (q11EdgeS004G012082F01LogDown + (1 : Rat))) = N3.frac (-75710880565) (1023800747211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082F01LogDown = ((q11EdgeS004G012082F01LogDown - (1 : Rat)) / (q11EdgeS004G012082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082F01LogDown = N3.frac (-75710880565) (1023800747211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt23 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-75710880565 : Int) * 1023800747211 = (-75710880565 : Int) * 1023800747211 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082F01LogDown = q11EdgeS004G012082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082F01LogH0 : Rat := ((97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052 : Rat) / 97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277)
def q11EdgeS004G012082F01LogH1 : Rat := ((31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519 : Rat) / 92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037)
def q11EdgeS004G012082F01LogH2 : Rat := ((89019212268940629980087668484992564353594438983585705582292066233775301472 : Rat) / 443356808912068539102556925031455141454580053592623164539300241103877682985)
def q11EdgeS004G012082F01LogH3 : Rat := ((12136850883814361900818736768425831930821747126151 : Rat) / 84596519185065757665667113018173398495831409952957)
def q11EdgeS004G012082F01LogH4 : Rat := ((1286826322979018935504084 : Rat) / 11529847669887821167063731)
def q11EdgeS004G012082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F01LogP1 : Rat := ((5732137435927694719225 : Rat) / 1048167969989801924278521)
def q11EdgeS004G012082F01LogP2 : Rat := ((32857399584363726482503490867827951584600625 : Rat) / 1098656093312542307346326143093161019426381947441)
def q11EdgeS004G012082F01LogP3 : Rat := ((188343130204766393308339071461118011253168815217779845643134515625 : Rat) / 1151576127044333867798849155925857510271636502837982245556624002867214761)
def q11EdgeS004G012082F01LogP4 : Rat := ((1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625 : Rat) / 1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481)
def q11EdgeS004G012082F01LogP5 : Rat := ((6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625 : Rat) / 1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601)
def q11EdgeS004G012082F01LogP6 : Rat := ((35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625 : Rat) / 1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121)
theorem q11EdgeS004G012082F01LogH6_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 6 0 = q11EdgeS004G012082F01LogH6 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082F01LogH5_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 5 1 = q11EdgeS004G012082F01LogH5 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5732137435927694719225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1048167969989801924278521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH6)) = q11EdgeS004G012082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 5 0 q11EdgeS004G012082F01LogH6 q11EdgeS004G012082F01LogH5 q11EdgeS004G012082F01LogH6_exact hBridge32
theorem q11EdgeS004G012082F01LogH4_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 4 2 = q11EdgeS004G012082F01LogH4 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH4 = N3.frac (1286826322979018935504084) (11529847669887821167063731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11529847669887821167063731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5732137435927694719225 : Int) * (1 : Int) * (11529847669887821167063731 : Int) = (5732137435927694719225 : Int) * 1048167969989801924278521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH5) = N3.frac (5732137435927694719225) (11529847669887821167063731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11529847669887821167063731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11529847669887821167063731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11529847669887821167063731 + (5732137435927694719225 : Int) * 9) * (11529847669887821167063731 : Int) = (1286826322979018935504084 : Int) * 9 * 11529847669887821167063731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH5)) = N3.frac (1286826322979018935504084) (11529847669887821167063731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11529847669887821167063731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11529847669887821167063731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1286826322979018935504084 : Int) * 11529847669887821167063731 = (1286826322979018935504084 : Int) * 11529847669887821167063731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH5)) = q11EdgeS004G012082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 4 1 q11EdgeS004G012082F01LogH5 q11EdgeS004G012082F01LogH4 q11EdgeS004G012082F01LogH5_exact hBridge32
theorem q11EdgeS004G012082F01LogH3_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 3 3 = q11EdgeS004G012082F01LogH3 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH3 = N3.frac (12136850883814361900818736768425831930821747126151) (84596519185065757665667113018173398495831409952957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F01LogH4 = N3.frac (1286826322979018935504084) (11529847669887821167063731) := rfl
  have hInt19 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11529847669887821167063731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12085217026437965380809587574024771213690201421851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5732137435927694719225 : Int) * (1286826322979018935504084 : Int) * (12085217026437965380809587574024771213690201421851 : Int) = (7376265339485217144164170628722959590220814900 : Int) * 1048167969989801924278521 * 11529847669887821167063731 := rfl
  have hBridge23 : ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH4) = N3.frac (7376265339485217144164170628722959590220814900) (12085217026437965380809587574024771213690201421851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12085217026437965380809587574024771213690201421851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84596519185065757665667113018173398495831409952957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12085217026437965380809587574024771213690201421851 + (7376265339485217144164170628722959590220814900 : Int) * 7) * (84596519185065757665667113018173398495831409952957 : Int) = (12136850883814361900818736768425831930821747126151 : Int) * 7 * 12085217026437965380809587574024771213690201421851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH4)) = N3.frac (12136850883814361900818736768425831930821747126151) (84596519185065757665667113018173398495831409952957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84596519185065757665667113018173398495831409952957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84596519185065757665667113018173398495831409952957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12136850883814361900818736768425831930821747126151 : Int) * 84596519185065757665667113018173398495831409952957 = (12136850883814361900818736768425831930821747126151 : Int) * 84596519185065757665667113018173398495831409952957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH4)) = q11EdgeS004G012082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 3 2 q11EdgeS004G012082F01LogH4 q11EdgeS004G012082F01LogH3 q11EdgeS004G012082F01LogH4_exact hBridge32
theorem q11EdgeS004G012082F01LogH2_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 2 4 = q11EdgeS004G012082F01LogH2 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH2 = N3.frac (89019212268940629980087668484992564353594438983585705582292066233775301472) (443356808912068539102556925031455141454580053592623164539300241103877682985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F01LogH3 = N3.frac (12136850883814361900818736768425831930821747126151) (84596519185065757665667113018173398495831409952957) := rfl
  have hInt19 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84596519185065757665667113018173398495831409952957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88671361782413707820511385006291028290916010718524632907860048220775536597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5732137435927694719225 : Int) * (12136850883814361900818736768425831930821747126151 : Int) * (88671361782413707820511385006291028290916010718524632907860048220775536597 : Int) = (69570097305384431915256695740307212535685653012214534886403602599952975 : Int) * 1048167969989801924278521 * 84596519185065757665667113018173398495831409952957 := rfl
  have hBridge23 : ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH3) = N3.frac (69570097305384431915256695740307212535685653012214534886403602599952975) (88671361782413707820511385006291028290916010718524632907860048220775536597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88671361782413707820511385006291028290916010718524632907860048220775536597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443356808912068539102556925031455141454580053592623164539300241103877682985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88671361782413707820511385006291028290916010718524632907860048220775536597 + (69570097305384431915256695740307212535685653012214534886403602599952975 : Int) * 5) * (443356808912068539102556925031455141454580053592623164539300241103877682985 : Int) = (89019212268940629980087668484992564353594438983585705582292066233775301472 : Int) * 5 * 88671361782413707820511385006291028290916010718524632907860048220775536597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH3)) = N3.frac (89019212268940629980087668484992564353594438983585705582292066233775301472) (443356808912068539102556925031455141454580053592623164539300241103877682985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443356808912068539102556925031455141454580053592623164539300241103877682985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443356808912068539102556925031455141454580053592623164539300241103877682985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89019212268940629980087668484992564353594438983585705582292066233775301472 : Int) * 443356808912068539102556925031455141454580053592623164539300241103877682985 = (89019212268940629980087668484992564353594438983585705582292066233775301472 : Int) * 443356808912068539102556925031455141454580053592623164539300241103877682985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH3)) = q11EdgeS004G012082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 2 3 q11EdgeS004G012082F01LogH3 q11EdgeS004G012082F01LogH2 q11EdgeS004G012082F01LogH3_exact hBridge32
theorem q11EdgeS004G012082F01LogH1_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 1 5 = q11EdgeS004G012082F01LogH1 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH1 = N3.frac (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519) (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F01LogH2 = N3.frac (89019212268940629980087668484992564353594438983585705582292066233775301472) (443356808912068539102556925031455141454580053592623164539300241103877682985) := rfl
  have hInt19 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (443356808912068539102556925031455141454580053592623164539300241103877682985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5732137435927694719225 : Int) * (89019212268940629980087668484992564353594438983585705582292066233775301472 : Int) * (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) = (102054071832717705206561876404453532156791063723971102038308752297202164092549817166161353839840 : Int) * 1048167969989801924278521 * 443356808912068539102556925031455141454580053592623164539300241103877682985 := rfl
  have hBridge23 : ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH2) = N3.frac (102054071832717705206561876404453532156791063723971102038308752297202164092549817166161353839840) (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 + (102054071832717705206561876404453532156791063723971102038308752297202164092549817166161353839840 : Int) * 3) * (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) = (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519 : Int) * 3 * 92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH2)) = N3.frac (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519) (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519 : Int) * 92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 = (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519 : Int) * 92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH2)) = q11EdgeS004G012082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 1 4 q11EdgeS004G012082F01LogH2 q11EdgeS004G012082F01LogH1 q11EdgeS004G012082F01LogH2_exact hBridge32
theorem q11EdgeS004G012082F01LogH0_exact : hsum (q11EdgeS004G012082F01LogY ^ 2) 0 6 = q11EdgeS004G012082F01LogH0 := by
  have hBridge1 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt2 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge6 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge8 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F01LogH0 = N3.frac (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052) (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F01LogH1 = N3.frac (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519) (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037) := rfl
  have hInt19 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5732137435927694719225 : Int) * (31082881163734011226744838104116714600696537555071463693277226483877251341942267443613373306017519 : Int) * (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) = (178171346735131514849428624487199897767580336862431143533059437246950814505098497495345855056315498294304797291636102775 : Int) * 1048167969989801924278521 * 92942481275703880564614828683136783205619239474042477773716753194740147533549152879341635856533037 := rfl
  have hBridge23 : ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH1) = N3.frac (178171346735131514849428624487199897767580336862431143533059437246950814505098497495345855056315498294304797291636102775) (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 + (178171346735131514849428624487199897767580336862431143533059437246950814505098497495345855056315498294304797291636102775 : Int) * 1) * (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) = (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052 : Int) * 1 * 97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH1)) = N3.frac (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052) (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052 : Int) * 97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 = (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052 : Int) * 97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F01LogY ^ 2) * q11EdgeS004G012082F01LogH1)) = q11EdgeS004G012082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 0 5 q11EdgeS004G012082F01LogH1 q11EdgeS004G012082F01LogH0 q11EdgeS004G012082F01LogH1_exact hBridge32
theorem q11EdgeS004G012082F01LogP0_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F01LogP0 := by
  have hBridge1 : q11EdgeS004G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082F01LogP1_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F01LogP1 := by
  have hBridge1 : q11EdgeS004G012082F01LogP1 = N3.frac (5732137435927694719225) (1048167969989801924278521) := rfl
  have hBridge2 : q11EdgeS004G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt4 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge8 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge10 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5732137435927694719225 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1 * 1048167969989801924278521 := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogP0 * (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5732137435927694719225 : Int) * 1048167969989801924278521 = (5732137435927694719225 : Int) * 1048167969989801924278521 := rfl
  have hBridge19 : (q11EdgeS004G012082F01LogP0 * (q11EdgeS004G012082F01LogY ^ 2)) = q11EdgeS004G012082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 0 q11EdgeS004G012082F01LogP0 q11EdgeS004G012082F01LogP1 q11EdgeS004G012082F01LogP0_exact hBridge19
theorem q11EdgeS004G012082F01LogP2_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F01LogP2 := by
  have hBridge1 : q11EdgeS004G012082F01LogP2 = N3.frac (32857399584363726482503490867827951584600625) (1098656093312542307346326143093161019426381947441) := rfl
  have hBridge2 : q11EdgeS004G012082F01LogP1 = N3.frac (5732137435927694719225) (1048167969989801924278521) := rfl
  have hBridge3 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt4 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge8 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge10 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge9.trans hBridge8
  have hInt11 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098656093312542307346326143093161019426381947441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5732137435927694719225 : Int) * (5732137435927694719225 : Int) * (1098656093312542307346326143093161019426381947441 : Int) = (32857399584363726482503490867827951584600625 : Int) * 1048167969989801924278521 * 1048167969989801924278521 := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogP1 * (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (32857399584363726482503490867827951584600625) (1098656093312542307346326143093161019426381947441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098656093312542307346326143093161019426381947441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098656093312542307346326143093161019426381947441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32857399584363726482503490867827951584600625 : Int) * 1098656093312542307346326143093161019426381947441 = (32857399584363726482503490867827951584600625 : Int) * 1098656093312542307346326143093161019426381947441 := rfl
  have hBridge19 : (q11EdgeS004G012082F01LogP1 * (q11EdgeS004G012082F01LogY ^ 2)) = q11EdgeS004G012082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 1 q11EdgeS004G012082F01LogP1 q11EdgeS004G012082F01LogP2 q11EdgeS004G012082F01LogP1_exact hBridge19
theorem q11EdgeS004G012082F01LogP3_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F01LogP3 := by
  have hBridge1 : q11EdgeS004G012082F01LogP3 = N3.frac (188343130204766393308339071461118011253168815217779845643134515625) (1151576127044333867798849155925857510271636502837982245556624002867214761) := rfl
  have hBridge2 : q11EdgeS004G012082F01LogP2 = N3.frac (32857399584363726482503490867827951584600625) (1098656093312542307346326143093161019426381947441) := rfl
  have hBridge3 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt4 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge8 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge10 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge9.trans hBridge8
  have hInt11 : (1098656093312542307346326143093161019426381947441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1151576127044333867798849155925857510271636502837982245556624002867214761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32857399584363726482503490867827951584600625 : Int) * (5732137435927694719225 : Int) * (1151576127044333867798849155925857510271636502837982245556624002867214761 : Int) = (188343130204766393308339071461118011253168815217779845643134515625 : Int) * 1098656093312542307346326143093161019426381947441 * 1048167969989801924278521 := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogP2 * (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (188343130204766393308339071461118011253168815217779845643134515625) (1151576127044333867798849155925857510271636502837982245556624002867214761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1151576127044333867798849155925857510271636502837982245556624002867214761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1151576127044333867798849155925857510271636502837982245556624002867214761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188343130204766393308339071461118011253168815217779845643134515625 : Int) * 1151576127044333867798849155925857510271636502837982245556624002867214761 = (188343130204766393308339071461118011253168815217779845643134515625 : Int) * 1151576127044333867798849155925857510271636502837982245556624002867214761 := rfl
  have hBridge19 : (q11EdgeS004G012082F01LogP2 * (q11EdgeS004G012082F01LogY ^ 2)) = q11EdgeS004G012082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 2 q11EdgeS004G012082F01LogP2 q11EdgeS004G012082F01LogP3 q11EdgeS004G012082F01LogP2_exact hBridge19
theorem q11EdgeS004G012082F01LogP4_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F01LogP4 := by
  have hBridge1 : q11EdgeS004G012082F01LogP4 = N3.frac (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625) (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481) := rfl
  have hBridge2 : q11EdgeS004G012082F01LogP3 = N3.frac (188343130204766393308339071461118011253168815217779845643134515625) (1151576127044333867798849155925857510271636502837982245556624002867214761) := rfl
  have hBridge3 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt4 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge8 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge10 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge9.trans hBridge8
  have hInt11 : (1151576127044333867798849155925857510271636502837982245556624002867214761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188343130204766393308339071461118011253168815217779845643134515625 : Int) * (5732137435927694719225 : Int) * (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 : Int) = (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625 : Int) * 1151576127044333867798849155925857510271636502837982245556624002867214761 * 1048167969989801924278521 := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogP3 * (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625) (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625 : Int) * 1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 = (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625 : Int) * 1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 := rfl
  have hBridge19 : (q11EdgeS004G012082F01LogP3 * (q11EdgeS004G012082F01LogY ^ 2)) = q11EdgeS004G012082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 3 q11EdgeS004G012082F01LogP3 q11EdgeS004G012082F01LogP4 q11EdgeS004G012082F01LogP3_exact hBridge19
theorem q11EdgeS004G012082F01LogP5_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F01LogP5 := by
  have hBridge1 : q11EdgeS004G012082F01LogP5 = N3.frac (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625) (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601) := rfl
  have hBridge2 : q11EdgeS004G012082F01LogP4 = N3.frac (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625) (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481) := rfl
  have hBridge3 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt4 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge8 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge10 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge9.trans hBridge8
  have hInt11 : (1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1079608707446545585805932265192310233007259312038532365224517188886426435896640750390625 : Int) * (5732137435927694719225 : Int) * (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 : Int) = (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625 : Int) * 1207045211372777669670322450430347833839210902260291919139178612918703214721417569861579686448481 * 1048167969989801924278521 := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogP4 * (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625) (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625 : Int) * 1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 = (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625 : Int) * 1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 := rfl
  have hBridge19 : (q11EdgeS004G012082F01LogP4 * (q11EdgeS004G012082F01LogY ^ 2)) = q11EdgeS004G012082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 4 q11EdgeS004G012082F01LogP4 q11EdgeS004G012082F01LogP5 q11EdgeS004G012082F01LogP4_exact hBridge19
theorem q11EdgeS004G012082F01LogP6_exact : (q11EdgeS004G012082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F01LogP6 := by
  have hBridge1 : q11EdgeS004G012082F01LogP6 = N3.frac (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625) (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121) := rfl
  have hBridge2 : q11EdgeS004G012082F01LogP5 = N3.frac (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625) (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601) := rfl
  have hBridge3 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hInt4 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge8 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge10 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge9.trans hBridge8
  have hInt11 : (1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6188465488107854510559677256303586438851432211527181288030900103154884564206941898923344037601199168447265625 : Int) * (5732137435927694719225 : Int) * (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 : Int) = (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625 : Int) * 1265186128890515744814844240423359881429395957124421856958968825105284491145466018967701963800181083206529256526761376601 * 1048167969989801924278521 := rfl
  have hBridge15 : (q11EdgeS004G012082F01LogP5 * (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625) (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625 : Int) * 1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 = (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625 : Int) * 1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 := rfl
  have hBridge19 : (q11EdgeS004G012082F01LogP5 * (q11EdgeS004G012082F01LogY ^ 2)) = q11EdgeS004G012082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01LogY ^ 2) 5 q11EdgeS004G012082F01LogP5 q11EdgeS004G012082F01LogP6 q11EdgeS004G012082F01LogP5_exact hBridge19
def q11EdgeS004G012082F01LogPositive : QI := ⟨((2885576601463 : Rat) / 1099511627776), ((2885576601465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F01LogPositive_exact : logPos q11EdgeS004G012082F01LogArgument q11EdgeS004G012082F01LogK = q11EdgeS004G012082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082F01LogArgument q11EdgeS004G012082F01LogK q11EdgeS004G012082F01LogDown q11EdgeS004G012082F01LogUp q11EdgeS004G012082F01LogY q11EdgeS004G012082F01LogH0 q11EdgeS004G012082F01LogP6 q11EdgeS004G012082F01LogPositive
    q11EdgeS004G012082F01LogDown_exact q11EdgeS004G012082F01LogUp_exact q11EdgeS004G012082F01LogY_exact q11EdgeS004G012082F01LogH0_exact q11EdgeS004G012082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F01LogDown = N3.frac (474044933323) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G012082F01LogUp = N3.frac (948089866647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082F01LogY = N3.frac (-75710880565) (1023800747211) := rfl
  have hBridge7 : q11EdgeS004G012082F01LogH0 = N3.frac (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052) (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277) := rfl
  have hBridge8 : q11EdgeS004G012082F01LogP6 = N3.frac (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625) (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (474044933323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474044933322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1023800747211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023800747210 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-75710880565 : Int) * 1 < (0 : Int) * 1023800747211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75710880564 rfl
  have hBridge16 : q11EdgeS004G012082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082F01LogY) = N3.frac (75710880565) (1023800747211) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75710880565) (1023800747211))
  have hInt18 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-75710880565 : Int) * (97597503271304843865592435137085910767831069035442914129373658970353856632705981958008397067670258905197057549852262101052 : Int) * (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) = (-7389192913615957825613841769631420792287505511838688223524560052561501715305935672783818595657479194774002081946296149327823932854380 : Int) * 1023800747211 * 97419331924569712350743006512598710870063488698580482985840599533106905818200883460513051212613943406902752752560625998277 := rfl
  have hBridge22 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0) = N3.frac (-7389192913615957825613841769631420792287505511838688223524560052561501715305935672783818595657479194774002081946296149327823932854380) (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7389192913615957825613841769631420792287505511838688223524560052561501715305935672783818595657479194774002081946296149327823932854380 : Int) * (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) = (-14778385827231915651227683539262841584575011023677376447049120105123003430611871345567637191314958389548004163892592298655647865708760 : Int) * 1 * 99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) = N3.frac (-14778385827231915651227683539262841584575011023677376447049120105123003430611871345567637191314958389548004163892592298655647865708760) (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1357690403593346830934744154741004638156848853766432640345880963306566241131211030770703745917803936589950431689634014733196761768805423474428400088195969531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75710880565 : Int) * (35473134695329586910936547469066687140791806965810591418115269171494975137914566918167732003035461331107964417547161438203369140625 : Int) * (1357690403593346830934744154741004638156848853766432640345880963306566241131211030770703745917803936589950431689634014733196761768805423474428400088195969531 : Int) = (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * 1023800747211 * 1326127576378427776551422943910642015766866195146098944163061922524813488418440648700183815202925566513708684718552449207757996474648485696287121 := rfl
  have hBridge32 : ((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) = N3.frac (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125) (1357690403593346830934744154741004638156848853766432640345880963306566241131211030770703745917803936589950431689634014733196761768805423474428400088195969531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1023800747211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-75710880565 : Int) * (-75710880565 : Int) * (1048167969989801924278521 : Int) = (5732137435927694719225 : Int) * 1023800747211 * 1023800747211 := rfl
  have hBridge37 : (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) = N3.frac (5732137435927694719225) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082F01LogY ^ 2) = (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogY) := pow_two q11EdgeS004G012082F01LogY
  have hBridge39 : (q11EdgeS004G012082F01LogY ^ 2) = N3.frac (5732137435927694719225) (1048167969989801924278521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1048167969989801924278521 - (5732137435927694719225 : Int) * 1) * (1048167969989801924278521 : Int) = (1042435832553874229559296 : Int) * 1 * 1048167969989801924278521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2)) = N3.frac (1042435832553874229559296) (1048167969989801924278521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1357690403593346830934744154741004638156848853766432640345880963306566241131211030770703745917803936589950431689634014733196761768805423474428400088195969531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1048167969989801924278521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1350265574547184579789894279996520215379708306600800767098120048112675079914585943543388065496200916331532763200025843034733620250748458351656295515140653056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1042435832553874229559296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * 1048167969989801924278521 * (1350265574547184579789894279996520215379708306600800767098120048112675079914585943543388065496200916331532763200025843034733620250748458351656295515140653056 : Int) = (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * 1357690403593346830934744154741004638156848853766432640345880963306566241131211030770703745917803936589950431689634014733196761768805423474428400088195969531 * (1042435832553874229559296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))) = N3.frac (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125) (1350265574547184579789894279996520215379708306600800767098120048112675079914585943543388065496200916331532763200025843034733620250748458351656295515140653056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1350265574547184579789894279996520215379708306600800767098120048112675079914585943543388065496200916331532763200025843034733620250748458351656295515140653056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * (675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 : Int) = (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * 1 * 1350265574547184579789894279996520215379708306600800767098120048112675079914585943543388065496200916331532763200025843034733620250748458351656295515140653056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2)))) = N3.frac (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125) (675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G012082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G012082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((948089866647 : Int) * 549755813888 - (474044933323 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G012082F01LogUp - q11EdgeS004G012082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (948089866646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (474044933323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (948089866646 : Int) = (1 : Int) * 1099511627776 * (474044933323 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082F01LogUp - q11EdgeS004G012082F01LogDown) / q11EdgeS004G012082F01LogDown) = N3.frac (1) (948089866646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51985224620066606321910929779866028292118769804130829533277621852337990576711558826420440521603735278764011383200994956837244379653815646538767377332915142656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14778385827231915651227683539262841584575011023677376447049120105123003430611871345567637191314958389548004163892592298655647865708760 : Int) * 675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 - (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * 99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447) * (51985224620066606321910929779866028292118769804130829533277621852337990576711558826420440521603735278764011383200994956837244379653815646538767377332915142656 : Int) = (-7702759466806645455589066526127596479093747788324359719881990590347134810417830497359087627803550180308921098073589159553677812819023249682089464009706207105 : Int) * 99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 * 675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) = N3.frac (-7702759466806645455589066526127596479093747788324359719881990590347134810417830497359087627803550180308921098073589159553677812819023249682089464009706207105) (51985224620066606321910929779866028292118769804130829533277621852337990576711558826420440521603735278764011383200994956837244379653815646538767377332915142656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51985224620066606321910929779866028292118769804130829533277621852337990576711558826420440521603735278764011383200994956837244379653815646538767377332915142656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24788486776383689080195870294507040163096794988694586531294642378014560020786075032434673558046214713460927669144151190203306379153163741368659676233728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7702759466806645455589066526127596479093747788324359719881990590347134810417830497359087627803550180308921098073589159553677812819023249682089464009706207105 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 51985224620066606321910929779866028292118769804130829533277621852337990576711558826420440521603735278764011383200994956837244379653815646538767377332915142656) * (24788486776383689080195870294507040163096794988694586531294642378014560020786075032434673558046214713460927669144151190203306379153163741368659676233728000000000000000000000 : Int) = (65055316943117067156411950494063955404300970986478171410692283485846882894094562278630161316636775213751614618236055070739993065894361959634019897113238343661344283777463179 : Int) * 51985224620066606321910929779866028292118769804130829533277621852337990576711558826420440521603735278764011383200994956837244379653815646538767377332915142656 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogK : Rat) * L2.lo)) = N3.frac (65055316943117067156411950494063955404300970986478171410692283485846882894094562278630161316636775213751614618236055070739993065894361959634019897113238343661344283777463179) (24788486776383689080195870294507040163096794988694586531294642378014560020786075032434673558046214713460927669144151190203306379153163741368659676233728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14778385827231915651227683539262841584575011023677376447049120105123003430611871345567637191314958389548004163892592298655647865708760 : Int) * 675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 + (2685702264184256017924704237723960982136709836719020725268939121645882565164294179115097286318746030299191013137182929902588909186466064453125 : Int) * 99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447) * (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 : Int) = (-2567586488935410619146794050233612024880379432777703555522378620385147797931032343814684108833322151775609337061641028045884895549272750330024916078593475285 : Int) * 99737984817170898194350025378631199474166347660616152435924878134935067909018267810573593244891664888464305283284355890613905398555447 * 675132787273592289894947139998260107689854153300400383549060024056337539957292971771694032748100458165766381600012921517366810125374229175828147757570326528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) = N3.frac (-2567586488935410619146794050233612024880379432777703555522378620385147797931032343814684108833322151775609337061641028045884895549272750330024916078593475285) (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (948089866646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2567586488935410619146794050233612024880379432777703555522378620385147797931032343814684108833322151775609337061641028045884895549272750330024916078593475285 : Int) * 948089866646 + (1 : Int) * 17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552) * (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 : Int) = (-2567586488917133440140556458895471062278651815967600222826224487823157479547999529233232479448234872586787311685259345748068732391145318775907220483599925973 : Int) * 17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 * 948089866646 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogUp - q11EdgeS004G012082F01LogDown) / q11EdgeS004G012082F01LogDown)) = N3.frac (-2567586488917133440140556458895471062278651815967600222826224487823157479547999529233232479448234872586787311685259345748068732391145318775907220483599925973) (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8262828925461229693398623431502346721032264996231528843764880792671520006928691677478224519348738237820309223048050396734435459717721247122886558744576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2567586488917133440140556458895471062278651815967600222826224487823157479547999529233232479448234872586787311685259345748068732391145318775907220483599925973 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552) * (8262828925461229693398623431502346721032264996231528843764880792671520006928691677478224519348738237820309223048050396734435459717721247122886558744576000000000000000000000 : Int) = (21685105647714470029922957873415734278613094642285616126831044499557009990218979814660158509774706874040582501883062589508222834158720055508950690483783675934192428099601447 : Int) * 17328408206688868773970309926622009430706256601376943177759207284112663525570519608806813507201245092921337127733664985612414793217938548846255792444305047552 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogUp - q11EdgeS004G012082F01LogDown) / q11EdgeS004G012082F01LogDown)) + ((q11EdgeS004G012082F01LogK : Rat) * L2.hi)) = N3.frac (21685105647714470029922957873415734278613094642285616126831044499557009990218979814660158509774706874040582501883062589508222834158720055508950690483783675934192428099601447) (8262828925461229693398623431502346721032264996231528843764880792671520006928691677478224519348738237820309223048050396734435459717721247122886558744576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24788486776383689080195870294507040163096794988694586531294642378014560020786075032434673558046214713460927669144151190203306379153163741368659676233728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2885576601463 : Int) * 24788486776383689080195870294507040163096794988694586531294642378014560020786075032434673558046214713460927669144151190203306379153163741368659676233728000000000000000000000 ≤ (65055316943117067156411950494063955404300970986478171410692283485846882894094562278630161316636775213751614618236055070739993065894361959634019897113238343661344283777463179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2476923135547420556205161275937887774988223423050979914719014470448958799093508555941753855278106476719843371405283161928406735199533575377980742998681144511410086193659904 rfl
  have hInt115 : (65055316943117067156411950494063955404300970986478171410692283485846882894094562278630161316636775213751614618236055070739993065894361959634019897113238343661344283777463179 : Int) * 1099511627776 < ((2885576601463 : Int)+1) * 24788486776383689080195870294507040163096794988694586531294642378014560020786075032434673558046214713460927669144151190203306379153163741368659676233728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22311563640836268523990709018569152388108571565643606616575627907565601221692566476492919702768108236741084297738868028274899643953630165990678933235046855488589913806340095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogK : Rat) * L2.lo))) = N3.frac (2885576601463) 1099511627776 := root129_rdn_cert (2885576601463 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8262828925461229693398623431502346721032264996231528843764880792671520006928691677478224519348738237820309223048050396734435459717721247122886558744576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2885576601465 : Int)-1) * 8262828925461229693398623431502346721032264996231528843764880792671520006928691677478224519348738237820309223048050396734435459717721247122886558744576000000000000000000000 < (21685105647714470029922957873415734278613094642285616126831044499557009990218979814660158509774706874040582501883062589508222834158720055508950690483783675934192428099601447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217599298276321981550106831297476132178460447124061844044266360788471417561372929479367203545385968101130014326630131873834729980765675764337934201530075806629247814991871 rfl
  have hInt119 : (21685105647714470029922957873415734278613094642285616126831044499557009990218979814660158509774706874040582501883062589508222834158720055508950690483783675934192428099601447 : Int) * 1099511627776 ≤ (2885576601465 : Int) * 8262828925461229693398623431502346721032264996231528843764880792671520006928691677478224519348738237820309223048050396734435459717721247122886558744576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6045229627184907711848516600204870588853804549107466999720614431883048589367318747998857315803352269719179208721420264860600729736955571358548624543045924193370752185008128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogUp - q11EdgeS004G012082F01LogDown) / q11EdgeS004G012082F01LogDown)) + ((q11EdgeS004G012082F01LogK : Rat) * L2.hi))) = N3.frac (2885576601465) 1099511627776 := root129_rup_cert (2885576601465 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082F01LogPositive.lo = N3.frac (2885576601463) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G012082F01LogPositive.hi = N3.frac (2885576601465) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2885576601463 : Int) * 1099511627776 = (2885576601463 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogK : Rat) * L2.lo))) = q11EdgeS004G012082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2885576601465 : Int) * 1099511627776 = (2885576601465 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082F01LogY * q11EdgeS004G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F01LogY) * q11EdgeS004G012082F01LogP6) / ((1 : Rat) - (q11EdgeS004G012082F01LogY ^ 2))))) + ((q11EdgeS004G012082F01LogUp - q11EdgeS004G012082F01LogDown) / q11EdgeS004G012082F01LogDown)) + ((q11EdgeS004G012082F01LogK : Rat) * L2.hi))) = q11EdgeS004G012082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082F01LogValue : QI := ⟨((2885576601463 : Rat) / 1099511627776), ((2885576601465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F01LogValue_exact : logI q11EdgeS004G012082F01LogArgument = q11EdgeS004G012082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082F01LogArgument q11EdgeS004G012082F01LogK q11EdgeS004G012082F01LogPositive q11EdgeS004G012082F01LogValue q11EdgeS004G012082F01LogK_exact q11EdgeS004G012082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F01LogArgument = N3.frac (426037639689045092909500030447744574964177641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (426037639689045092909500030447744574964177641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426037639689045092909500030447744574964177640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F01LogPositive.lo = N3.frac (2885576601463) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082F01LogPositive.hi = N3.frac (2885576601465) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082F01LogValue.lo = N3.frac (2885576601463) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082F01LogValue.hi = N3.frac (2885576601465) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2885576601463 : Int) * 1099511627776 = (2885576601463 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082F01LogPositive.lo = q11EdgeS004G012082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2885576601465 : Int) * 1099511627776 = (2885576601465 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082F01LogPositive.hi = q11EdgeS004G012082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082F01AtanMagnitude : Rat := ((20283817144845272776621 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082F01AtanReduced : Rat := ((3821570583350000000000 : Rat) / 20283817144845272776621)
def q11EdgeS004G012082F01AtanRatio : Rat := ((-4997534811445272776621 : Rat) / 84956839162731091106484)
def q11EdgeS004G012082F01AtanDown : Rat := ((-64678108197 : Rat) / 1099511627776)
def q11EdgeS004G012082F01AtanUp : Rat := ((-16169527049 : Rat) / 274877906944)
def q11EdgeS004G012082F01AtanIndex : Nat := 1
theorem q11EdgeS004G012082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082F01AtanArgument = q11EdgeS004G012082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082F01AtanArgument = N3.frac (20283817144845272776621) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (20283817144845272776621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20283817144845272776621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082F01AtanMagnitude = N3.frac (20283817144845272776621) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20283817144845272776621 : Int) * 3821570583350000000000 = (20283817144845272776621 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082F01AtanArgument = q11EdgeS004G012082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082F01AtanMagnitude = q11EdgeS004G012082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G012082F01AtanMagnitude = N3.frac (20283817144845272776621) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (20283817144845272776621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16462246561495272776620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (20283817144845272776621 : Int) = (3821570583350000000000 : Int) * 1 * (20283817144845272776621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082F01AtanMagnitude) = N3.frac (3821570583350000000000) (20283817144845272776621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082F01AtanReduced = N3.frac (3821570583350000000000) (20283817144845272776621) := rfl
  have hInt14 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 20283817144845272776621 = (3821570583350000000000 : Int) * 20283817144845272776621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082F01AtanMagnitude) = q11EdgeS004G012082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082F01AtanIndex_exact : atIdx q11EdgeS004G012082F01AtanReduced = q11EdgeS004G012082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G012082F01AtanReduced = N3.frac (3821570583350000000000) (20283817144845272776621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20283817144845272776621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20283817144845272776620 rfl
  have hInt12 : (1 : Int) * 20283817144845272776621 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10288747521954727223379 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20283817144845272776621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20283817144845272776620 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3821570583350000000000 : Int) * 8 < (3 : Int) * 20283817144845272776621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30278886767735818329862 rfl
  have hBridge25 : q11EdgeS004G012082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G012082F01AtanIndex]
theorem q11EdgeS004G012082F01AtanRatio_exact : (q11EdgeS004G012082F01AtanReduced - (q11EdgeS004G012082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082F01AtanReduced * ((q11EdgeS004G012082F01AtanIndex : Rat) / 4)) = q11EdgeS004G012082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G012082F01AtanReduced = N3.frac (3821570583350000000000) (20283817144845272776621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G012082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G012082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81135268579381091106484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 4 - (1 : Int) * 20283817144845272776621) * (81135268579381091106484 : Int) = (-4997534811445272776621 : Int) * 20283817144845272776621 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082F01AtanReduced - ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4997534811445272776621) (81135268579381091106484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (20283817144845272776621 : Int) = (955392645837500000000 : Int) * 20283817144845272776621 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082F01AtanReduced * ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (955392645837500000000) (20283817144845272776621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20283817144845272776621 + (955392645837500000000 : Int) * 1) * (20283817144845272776621 : Int) = (21239209790682772776621 : Int) * 1 * 20283817144845272776621 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082F01AtanReduced * ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21239209790682772776621) (20283817144845272776621) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81135268579381091106484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20283817144845272776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84956839162731091106484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21239209790682772776621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4997534811445272776621 : Int) * 20283817144845272776621 * (84956839162731091106484 : Int) = (-4997534811445272776621 : Int) * 81135268579381091106484 * (21239209790682772776621 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F01AtanReduced - ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F01AtanReduced * ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4997534811445272776621) (84956839162731091106484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082F01AtanRatio = N3.frac (-4997534811445272776621) (84956839162731091106484) := rfl
  have hInt35 : (84956839162731091106484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (84956839162731091106484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4997534811445272776621 : Int) * 84956839162731091106484 = (-4997534811445272776621 : Int) * 84956839162731091106484 := rfl
  have hBridge38 : ((q11EdgeS004G012082F01AtanReduced - ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F01AtanReduced * ((q11EdgeS004G012082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082F01AtanDown_exact : rdn q11EdgeS004G012082F01AtanRatio = q11EdgeS004G012082F01AtanDown := by
  have hBridge1 : q11EdgeS004G012082F01AtanRatio = N3.frac (-4997534811445272776621) (84956839162731091106484) := rfl
  have hInt2 : 0 < (84956839162731091106484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64678108197 : Int) * 84956839162731091106484 ≤ (-4997534811445272776621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42831294838141653224452 rfl
  have hInt4 : (-4997534811445272776621 : Int) * 1099511627776 < ((-64678108197 : Int)+1) * 84956839162731091106484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42125544324589437882031 rfl
  have hBridge5 : (rdn q11EdgeS004G012082F01AtanRatio) = N3.frac (-64678108197) 1099511627776 := root129_rdn_cert (-64678108197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64678108197 : Int) * 1099511627776 = (-64678108197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082F01AtanRatio) = q11EdgeS004G012082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082F01AtanUp_exact : rup q11EdgeS004G012082F01AtanRatio = q11EdgeS004G012082F01AtanUp := by
  have hBridge1 : q11EdgeS004G012082F01AtanRatio = N3.frac (-4997534811445272776621) (84956839162731091106484) := rfl
  have hInt2 : 0 < (84956839162731091106484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64678108196 : Int)-1) * 84956839162731091106484 < (-4997534811445272776621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42831294838141653224451 rfl
  have hInt4 : (-4997534811445272776621 : Int) * 1099511627776 ≤ (-64678108196 : Int) * 84956839162731091106484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42125544324589437882032 rfl
  have hBridge5 : (rup q11EdgeS004G012082F01AtanRatio) = N3.frac (-64678108196) 1099511627776 := root129_rup_cert (-64678108196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F01AtanUp = N3.frac (-16169527049) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64678108196 : Int) * 274877906944 = (-16169527049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082F01AtanRatio) = q11EdgeS004G012082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082F01AtanH0 : Rat := ((993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G012082F01AtanH1 : Rat := ((820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G012082F01AtanH2 : Rat := ((135711865335501240523742362433789763157779532731766733135842938302868941957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G012082F01AtanH3 : Rat := ((16033372940054474728328804556636607559924263616151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G012082F01AtanH4 : Rat := ((13260534696641435374450655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G012082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F01AtanP1 : Rat := ((4183257679942838590809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G012082F01AtanP2 : Rat := ((17499644816800740592007520752940700939274481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G012082F01AtanP3 : Rat := ((73205523576153586753132898443006984310894918448315853348894845129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G012082F01AtanP4 : Rat := ((306237568714181025756411548650110862703086106249224994994691323120211314789950657819361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G012082F01AtanP5 : Rat := ((1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G012082F01AtanP6 : Rat := ((5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G012082F01AtanH6_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 6 0 = q11EdgeS004G012082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082F01AtanH5_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 5 1 = q11EdgeS004G012082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4183257679942838590809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH6)) = q11EdgeS004G012082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F01AtanDown ^ 2) 5 0 q11EdgeS004G012082F01AtanH6 q11EdgeS004G012082F01AtanH5 q11EdgeS004G012082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e97d67473dc17aa : q11EdgeS004G012082F01AtanH4 = N3.frac (13260534696641435374450655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanH4_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 4 2 = q11EdgeS004G012082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH4 = N3.frac (13260534696641435374450655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e97d67473dc17aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4183257679942838590809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4183257679942838590809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH5) = N3.frac (-4183257679942838590809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4183257679942838590809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260534696641435374450655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH5)) = N3.frac (13260534696641435374450655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260534696641435374450655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260534696641435374450655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH5)) = q11EdgeS004G012082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F01AtanDown ^ 2) 4 1 q11EdgeS004G012082F01AtanH5 q11EdgeS004G012082F01AtanH4 q11EdgeS004G012082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3258797079c7a9a6 : q11EdgeS004G012082F01AtanH3 = N3.frac (16033372940054474728328804556636607559924263616151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanH3_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 3 3 = q11EdgeS004G012082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH3 = N3.frac (16033372940054474728328804556636607559924263616151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3258797079c7a9a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F01AtanH4 = N3.frac (13260534696641435374450655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e97d67473dc17aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4183257679942838590809 : Int) * (13260534696641435374450655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6163581512208195987389800463215093755856336655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH4) = N3.frac (-6163581512208195987389800463215093755856336655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6163581512208195987389800463215093755856336655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16033372940054474728328804556636607559924263616151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH4)) = N3.frac (16033372940054474728328804556636607559924263616151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16033372940054474728328804556636607559924263616151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16033372940054474728328804556636607559924263616151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH4)) = q11EdgeS004G012082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F01AtanDown ^ 2) 3 2 q11EdgeS004G012082F01AtanH4 q11EdgeS004G012082F01AtanH3 q11EdgeS004G012082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a122efae0e2cdf3 : q11EdgeS004G012082F01AtanH2 = N3.frac (135711865335501240523742362433789763157779532731766733135842938302868941957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanH2_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 2 4 = q11EdgeS004G012082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH2 = N3.frac (135711865335501240523742362433789763157779532731766733135842938302868941957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a122efae0e2cdf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F01AtanH3 = N3.frac (16033372940054474728328804556636607559924263616151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3258797079c7a9a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4183257679942838590809 : Int) * (16033372940054474728328804556636607559924263616151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-67071730486870570834309024682992512187345465531185327904147839332556159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH3) = N3.frac (-67071730486870570834309024682992512187345465531185327904147839332556159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-67071730486870570834309024682992512187345465531185327904147839332556159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135711865335501240523742362433789763157779532731766733135842938302868941957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH3)) = N3.frac (135711865335501240523742362433789763157779532731766733135842938302868941957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135711865335501240523742362433789763157779532731766733135842938302868941957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135711865335501240523742362433789763157779532731766733135842938302868941957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH3)) = q11EdgeS004G012082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F01AtanDown ^ 2) 2 3 q11EdgeS004G012082F01AtanH3 q11EdgeS004G012082F01AtanH2 q11EdgeS004G012082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5215993a49355462 : q11EdgeS004G012082F01AtanH1 = N3.frac (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanH1_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 1 5 = q11EdgeS004G012082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH1 = N3.frac (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5215993a49355462
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F01AtanH2 = N3.frac (135711865335501240523742362433789763157779532731766733135842938302868941957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a122efae0e2cdf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4183257679942838590809 : Int) * (135711865335501240523742362433789763157779532731766733135842938302868941957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-567717702924103859603955985083828769905423398750245754193580158652103450690056421079550694673213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH2) = N3.frac (-567717702924103859603955985083828769905423398750245754193580158652103450690056421079550694673213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-567717702924103859603955985083828769905423398750245754193580158652103450690056421079550694673213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH2)) = N3.frac (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH2)) = q11EdgeS004G012082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F01AtanDown ^ 2) 1 4 q11EdgeS004G012082F01AtanH2 q11EdgeS004G012082F01AtanH1 q11EdgeS004G012082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a26472436812d8b : q11EdgeS004G012082F01AtanH0 = N3.frac (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanH0_exact : hsum (-q11EdgeS004G012082F01AtanDown ^ 2) 0 6 = q11EdgeS004G012082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge8 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (-4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F01AtanH0 = N3.frac (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a26472436812d8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F01AtanH1 = N3.frac (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5215993a49355462
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4183257679942838590809 : Int) * (820651855720778070143271488920026077812324970911060579167030278535598284073476442495601751386562121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1144332726001095726991403422280458384745041533303749883660137703214341535852510658197627649156632189513851916994259381963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH1) = N3.frac (-1144332726001095726991403422280458384745041533303749883660137703214341535852510658197627649156632189513851916994259381963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1144332726001095726991403422280458384745041533303749883660137703214341535852510658197627649156632189513851916994259381963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH1)) = N3.frac (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F01AtanDown ^ 2)) * q11EdgeS004G012082F01AtanH1)) = q11EdgeS004G012082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F01AtanDown ^ 2) 0 5 q11EdgeS004G012082F01AtanH1 q11EdgeS004G012082F01AtanH0 q11EdgeS004G012082F01AtanH1_exact hBridge33
theorem q11EdgeS004G012082F01AtanP0_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc924dafc7e6e579 : q11EdgeS004G012082F01AtanP1 = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanP1_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP1 = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc924dafc7e6e579
  have hBridge2 : q11EdgeS004G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge10 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4183257679942838590809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01AtanP0 * (q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4183257679942838590809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4183257679942838590809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F01AtanP0 * (q11EdgeS004G012082F01AtanDown ^ 2)) = q11EdgeS004G012082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01AtanDown ^ 2) 0 q11EdgeS004G012082F01AtanP0 q11EdgeS004G012082F01AtanP1 q11EdgeS004G012082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c873c65c1fbd3d3 : q11EdgeS004G012082F01AtanP2 = N3.frac (17499644816800740592007520752940700939274481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanP2_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP2 = N3.frac (17499644816800740592007520752940700939274481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c873c65c1fbd3d3
  have hBridge2 : q11EdgeS004G012082F01AtanP1 = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc924dafc7e6e579
  have hBridge3 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge10 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4183257679942838590809 : Int) * (4183257679942838590809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17499644816800740592007520752940700939274481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01AtanP1 * (q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (17499644816800740592007520752940700939274481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17499644816800740592007520752940700939274481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17499644816800740592007520752940700939274481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F01AtanP1 * (q11EdgeS004G012082F01AtanDown ^ 2)) = q11EdgeS004G012082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01AtanDown ^ 2) 1 q11EdgeS004G012082F01AtanP1 q11EdgeS004G012082F01AtanP2 q11EdgeS004G012082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f187f6e4cb76c599 : q11EdgeS004G012082F01AtanP3 = N3.frac (73205523576153586753132898443006984310894918448315853348894845129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanP3_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP3 = N3.frac (73205523576153586753132898443006984310894918448315853348894845129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f187f6e4cb76c599
  have hBridge2 : q11EdgeS004G012082F01AtanP2 = N3.frac (17499644816800740592007520752940700939274481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c873c65c1fbd3d3
  have hBridge3 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge10 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17499644816800740592007520752940700939274481 : Int) * (4183257679942838590809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (73205523576153586753132898443006984310894918448315853348894845129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01AtanP2 * (q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (73205523576153586753132898443006984310894918448315853348894845129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73205523576153586753132898443006984310894918448315853348894845129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (73205523576153586753132898443006984310894918448315853348894845129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F01AtanP2 * (q11EdgeS004G012082F01AtanDown ^ 2)) = q11EdgeS004G012082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01AtanDown ^ 2) 2 q11EdgeS004G012082F01AtanP2 q11EdgeS004G012082F01AtanP3 q11EdgeS004G012082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c87c3aae36c0332d : q11EdgeS004G012082F01AtanP4 = N3.frac (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanP4_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP4 = N3.frac (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c87c3aae36c0332d
  have hBridge2 : q11EdgeS004G012082F01AtanP3 = N3.frac (73205523576153586753132898443006984310894918448315853348894845129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f187f6e4cb76c599
  have hBridge3 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge10 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73205523576153586753132898443006984310894918448315853348894845129 : Int) * (4183257679942838590809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01AtanP3 * (q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F01AtanP3 * (q11EdgeS004G012082F01AtanDown ^ 2)) = q11EdgeS004G012082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01AtanDown ^ 2) 3 q11EdgeS004G012082F01AtanP3 q11EdgeS004G012082F01AtanP4 q11EdgeS004G012082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8404baf865079372 : q11EdgeS004G012082F01AtanP5 = N3.frac (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanP5_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP5 = N3.frac (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8404baf865079372
  have hBridge2 : q11EdgeS004G012082F01AtanP4 = N3.frac (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c87c3aae36c0332d
  have hBridge3 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge10 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306237568714181025756411548650110862703086106249224994994691323120211314789950657819361 : Int) * (4183257679942838590809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01AtanP4 * (q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F01AtanP4 * (q11EdgeS004G012082F01AtanDown ^ 2)) = q11EdgeS004G012082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01AtanDown ^ 2) 4 q11EdgeS004G012082F01AtanP4 q11EdgeS004G012082F01AtanP5 q11EdgeS004G012082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2d31cc09ae0f2b8 : q11EdgeS004G012082F01AtanP6 = N3.frac (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanP6_exact : (q11EdgeS004G012082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G012082F01AtanP6 = N3.frac (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b2d31cc09ae0f2b8
  have hBridge2 : q11EdgeS004G012082F01AtanP5 = N3.frac (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8404baf865079372
  have hBridge3 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64678108197 : Int) * (-64678108197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4183257679942838590809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F01AtanDown ^ 2) = (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanDown) := pow_two q11EdgeS004G012082F01AtanDown
  have hBridge10 : (q11EdgeS004G012082F01AtanDown ^ 2) = N3.frac (4183257679942838590809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1281070661210620529930858138793559548429923522957881329101685184506469068224347078296797476176167882116853049 : Int) * (4183257679942838590809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F01AtanP5 * (q11EdgeS004G012082F01AtanDown ^ 2)) = N3.frac (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F01AtanP5 * (q11EdgeS004G012082F01AtanDown ^ 2)) = q11EdgeS004G012082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F01AtanDown ^ 2) 5 q11EdgeS004G012082F01AtanP5 q11EdgeS004G012082F01AtanP6 q11EdgeS004G012082F01AtanP5_exact hBridge19
def q11EdgeS004G012082F01AtanSeries : QI := ⟨((-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237 : Rat) / (5005 * 2 ^ 520)), ((-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G012082F01AtanShifted : QI := ⟨((305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G012082F01AtanPositive : QI := ⟨((2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G012082F01AtanValue : QI := ⟨((1522355598121 : Rat) / 1099511627776), ((1522355598123 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e695049d541d9573 : q11EdgeS004G012082F01AtanSeries.lo = N3.frac (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0ed291911439cef : q11EdgeS004G012082F01AtanSeries.hi = N3.frac (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanSeries_exact : atser q11EdgeS004G012082F01AtanRatio = q11EdgeS004G012082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082F01AtanRatio q11EdgeS004G012082F01AtanDown q11EdgeS004G012082F01AtanUp q11EdgeS004G012082F01AtanH0 q11EdgeS004G012082F01AtanP6 q11EdgeS004G012082F01AtanSeries
    q11EdgeS004G012082F01AtanDown_exact q11EdgeS004G012082F01AtanUp_exact q11EdgeS004G012082F01AtanH0_exact q11EdgeS004G012082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F01AtanDown = N3.frac (-64678108197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082F01AtanUp = N3.frac (-16169527049) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G012082F01AtanH0 = N3.frac (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a26472436812d8b
  have hBridge7 : q11EdgeS004G012082F01AtanP6 = N3.frac (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b2d31cc09ae0f2b8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64678108197 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64678108196 rfl
  have hBridge11 : q11EdgeS004G012082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-64678108197 : Int) * (993021870337458711290537477798879113232191688705947302556143714564934992940631349274215833363696432913308869292513525567797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-64226775971673459430869568491359388690955108425567402552106557837712350255685585605847829092627680339829942969380920648759900224932009 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanH0) = N3.frac (-64226775971673459430869568491359388690955108425567402552106557837712350255685585605847829092627680339829942969380920648759900224932009) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082F01AtanDown) = N3.frac (64678108197) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64678108197) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64678108197 : Int) * (5359048682058778625130886966552260870497458190802985346408600311717703376052707266475282962487242769954098168348673031588895026641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) = N3.frac (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) / (13 : Rat)) = N3.frac (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-64226775971673459430869568491359388690955108425567402552106557837712350255685585605847829092627680339829942969380920648759900224932009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanH0) - (((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) / (13 : Rat))) = N3.frac (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-64226775971673459430869568491359388690955108425567402552106557837712350255685585605847829092627680339829942969380920648759900224932009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (346613130491187936629886410509244248637004006078239356545620976332605545876689179355856462273940580107297142056014995158482551356761795476277 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1009390301175886471236904707222131109967158247327803153465404118670785279175794329925555411356204580368922005941219342340356147342102609634746151234646722671947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanH0) + (((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) / (13 : Rat))) = N3.frac (-1009390301175886471236904707222131109967158247327803153465404118670785279175794329925555411356204580368922005941219342340356147342102609634746151234646722671947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16169527049 : Int) * 1099511627776 - (-64678108197 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G012082F01AtanUp - q11EdgeS004G012082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1009390301175886471236904707222131109967158247327803153465404118670785279175794329925555411356204580368922005941219342340356147342102609634746151234646722671947 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanH0) + (((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F01AtanUp - q11EdgeS004G012082F01AtanDown)) = N3.frac (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082F01AtanSeries.lo = N3.frac (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e695049d541d9573
  have hBridge53 : q11EdgeS004G012082F01AtanSeries.hi = N3.frac (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0ed291911439cef
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanH0) - (((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) / (13 : Rat))) = q11EdgeS004G012082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082F01AtanDown * q11EdgeS004G012082F01AtanH0) + (((-q11EdgeS004G012082F01AtanDown) * q11EdgeS004G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F01AtanUp - q11EdgeS004G012082F01AtanDown)) = q11EdgeS004G012082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1bdfeeeee4b15ef5 : q11EdgeS004G012082F01AtanShifted.lo = N3.frac (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b4f79721ed48662 : q11EdgeS004G012082F01AtanShifted.hi = N3.frac (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanShifted_exact : atanS q11EdgeS004G012082F01AtanReduced = q11EdgeS004G012082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082F01AtanReduced q11EdgeS004G012082F01AtanRatio q11EdgeS004G012082F01AtanIndex q11EdgeS004G012082F01AtanSeries q11EdgeS004G012082F01AtanShifted
    q11EdgeS004G012082F01AtanIndex_exact q11EdgeS004G012082F01AtanRatio_exact q11EdgeS004G012082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082F01AtanSeries.lo = N3.frac (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e695049d541d9573
  have hBridge9 : q11EdgeS004G012082F01AtanSeries.hi = N3.frac (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0ed291911439cef
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1009390301175886738129015185436842314979694339445874603958488798915089819303946106031825736406872684378397956875466024959155530473648881666310695941229239405237 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G012082F01AtanSeries.lo) = N3.frac (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1009390301160262119742573166104066215832043449967531419761365938060735198592869344372762484427502448323089228625564408550093507194510892516471313366688740341067 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G012082F01AtanSeries.hi) = N3.frac (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082F01AtanShifted.lo = N3.frac (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bdfeeeee4b15ef5
  have hBridge21 : q11EdgeS004G012082F01AtanShifted.hi = N3.frac (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b4f79721ed48662
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G012082F01AtanSeries.lo) = q11EdgeS004G012082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G012082F01AtanSeries.hi) = q11EdgeS004G012082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5c79677a62a7670c : q11EdgeS004G012082F01AtanPositive.lo = N3.frac (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27ae48c33f08ba8e : q11EdgeS004G012082F01AtanPositive.hi = N3.frac (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F01AtanPositive_exact : atanP q11EdgeS004G012082F01AtanMagnitude = q11EdgeS004G012082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082F01AtanMagnitude q11EdgeS004G012082F01AtanReduced q11EdgeS004G012082F01AtanShifted q11EdgeS004G012082F01AtanPositive
    q11EdgeS004G012082F01AtanReduced_exact q11EdgeS004G012082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F01AtanMagnitude = N3.frac (20283817144845272776621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (20283817144845272776621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16462246561495272776620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082F01AtanShifted.lo = N3.frac (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bdfeeeee4b15ef5
  have hBridge24 : q11EdgeS004G012082F01AtanShifted.hi = N3.frac (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b4f79721ed48662
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (305093422390111040140211864858833930541155631002132920525475646476818984905901811553980424797572346577514921933828929905545702801583238971945144152585628939847036349068892837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F01AtanShifted.hi) = N3.frac (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (305093422388620960411055339092296283220299984584730123088803780581397778976613323998258484221755667138334343773408302649464751938922606757941087400907249798377850232698021211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F01AtanShifted.lo) = N3.frac (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082F01AtanPositive.lo = N3.frac (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c79677a62a7670c
  have hBridge46 : q11EdgeS004G012082F01AtanPositive.hi = N3.frac (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27ae48c33f08ba8e
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F01AtanShifted.hi) = q11EdgeS004G012082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F01AtanShifted.lo) = q11EdgeS004G012082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082F01AtanValue_exact : atanI q11EdgeS004G012082F01AtanArgument = q11EdgeS004G012082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082F01AtanArgument q11EdgeS004G012082F01AtanMagnitude q11EdgeS004G012082F01AtanPositive q11EdgeS004G012082F01AtanValue
    q11EdgeS004G012082F01AtanMagnitude_exact q11EdgeS004G012082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F01AtanArgument = N3.frac (20283817144845272776621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (20283817144845272776621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20283817144845272776621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F01AtanPositive.lo = N3.frac (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c79677a62a7670c
  have hBridge10 : q11EdgeS004G012082F01AtanPositive.hi = N3.frac (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27ae48c33f08ba8e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1522355598121 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1368541361675039208540777999628973131710361686638626606230677284720686058719302870221793838036915591362499019100882662849948593259798626265385857951602871830328577462766665728 rfl
  have hInt13 : (2268392464105499729856784649348432564673225792768081141462055723153471810003509483180309124946859581365449169843710302806701987805053660517733052733927142631651288065613997403 : Int) * 1099511627776 < ((1522355598121 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 269790637576979797400823443633240243974067657405927320905710045011428906381236744497282843172199439291519766304961152690164643641417012957805070106879816169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G012082F01AtanPositive.lo) = N3.frac (1522355598121) 1099511627776 := root129_rdn_cert (1522355598121 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1522355598123 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1368569359950758472333350472092854993932520567902289856592476970917171455876612477360775823951148299057349260889699187828007332288109157390672187732585442179257458715938258943 rfl
  have hInt17 : (2268392464106989809594132835111230307023789446401795005777149735769115785568479907384691640348178958878225131410176505216053032594743511809437675670111599969236428822277282469 : Int) * 1099511627776 ≤ (1522355598123 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269762639301260533608250971169358381751908776142264070543910358814943509223927137358300857257966731596669524516144627712105904613106481832518740325897245820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G012082F01AtanPositive.hi) = N3.frac (1522355598123) 1099511627776 := root129_rup_cert (1522355598123 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082F01AtanValue.lo = N3.frac (1522355598121) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G012082F01AtanValue.hi = N3.frac (1522355598123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1522355598121 : Int) * 1099511627776 = (1522355598121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082F01AtanPositive.lo) = q11EdgeS004G012082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1522355598123 : Int) * 1099511627776 = (1522355598123 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082F01AtanPositive.hi) = q11EdgeS004G012082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082F01 : EV := ⟨⟨((2299943709419 : Rat) / 1099511627776), ((2299943709425 : Rat) / 1099511627776)⟩, ⟨((2885576601463 : Rat) / 2199023255552), ((2885576601465 : Rat) / 2199023255552)⟩, ⟨((1522355598121 : Rat) / 1099511627776), ((1522355598123 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G012082F01AtU_exact : edge q11EdgeS004G012082F01U q11EdgeS004G012082Y = q11EdgeS004G012082F01 := by
  refine q11Edge082_exact q11EdgeS004G012082F01U q11EdgeS004G012082Y q11EdgeS004G012082F01LogArgument q11EdgeS004G012082F01AtanArgument q11EdgeS004G012082F01LogValue q11EdgeS004G012082F01AtanValue q11EdgeS004G012082F01
    q11EdgeS004G012082F01LogArgument_exact q11EdgeS004G012082F01AtanArgument_exact q11EdgeS004G012082F01LogValue_exact q11EdgeS004G012082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F01U = N3.frac (20283817144845272776621) (5556984104937970645000) := rfl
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
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (20283817144845272776621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20283817144845272776621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082F01LogValue.lo = N3.frac (2885576601463) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082F01LogValue.hi = N3.frac (2885576601465) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2885576601463 : Int) * (2199023255552 : Int) = (2885576601463 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) = N3.frac (2885576601463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2885576601465 : Int) * (2199023255552 : Int) = (2885576601465 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) = N3.frac (2885576601465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082F01AtanValue.lo = N3.frac (1522355598121) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G012082F01AtanValue.hi = N3.frac (1522355598123) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2885576601463 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (686553345911 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) - (1 : Rat)) = N3.frac (686553345911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20283817144845272776621 : Int) * (686553345911 : Int) * (12219937277491413006788109271040000 : Int) = (13925922528640428951180628846746731 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) - (1 : Rat))) = N3.frac (13925922528640428951180628846746731) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (1522355598121 : Int) * (9546825998040166411553210368 : Int) = (9090295892464700209195859375 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.lo) = N3.frac (9090295892464700209195859375) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (718819839852436059222829957120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((13925922528640428951180628846746731 : Int) * 9546825998040166411553210368 + (9090295892464700209195859375 : Int) * 12219937277491413006788109271040000) * (718819839852436059222829957120000 : Int) = (1503617721823249718761842873338043 : Int) * 12219937277491413006788109271040000 * 9546825998040166411553210368 := rfl
  have hBridge57 : ((q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.lo)) = N3.frac (1503617721823249718761842873338043) (718819839852436059222829957120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2885576601465 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (686553345913 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) - (1 : Rat)) = N3.frac (686553345913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20283817144845272776621 : Int) * (686553345913 : Int) * (12219937277491413006788109271040000 : Int) = (13925922528680996585470319392299973 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) - (1 : Rat))) = N3.frac (13925922528680996585470319392299973) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (1522355598123 : Int) * (9546825998040166411553210368 : Int) = (9090295892476642617268828125 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.hi) = N3.frac (9090295892476642617268828125) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((13925922528680996585470319392299973 : Int) * 9546825998040166411553210368 + (9090295892476642617268828125 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (25561501271051099135574419392299973 : Int) * 12219937277491413006788109271040000 * 9546825998040166411553210368 := rfl
  have hBridge77 : ((q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.hi)) = N3.frac (25561501271051099135574419392299973) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (718819839852436059222829957120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2299943709419 : Int) * 718819839852436059222829957120000 ≤ (1503617721823249718761842873338043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538741205498167072207139523002368 rfl
  have hInt80 : (1503617721823249718761842873338043 : Int) * 1099511627776 < ((2299943709419 : Int)+1) * 718819839852436059222829957120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180078634354268987015690434117631 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.lo))) = N3.frac (2299943709419) 1099511627776 := root129_rdn_cert (2299943709419 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2299943709425 : Int)-1) * 12219937277491413006788109271040000 < (25561501271051099135574419392299973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470944889931046002661815429890047 rfl
  have hInt84 : (25561501271051099135574419392299973 : Int) * 1099511627776 ≤ (2299943709425 : Int) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2748992387560367004126293841149952 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.hi))) = N3.frac (2299943709425) 1099511627776 := root129_rup_cert (2299943709425 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082F01.g.lo = N3.frac (2299943709419) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2299943709419 : Int) * 1099511627776 = (2299943709419 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.lo))) = q11EdgeS004G012082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082F01.g.hi = N3.frac (2299943709425) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2299943709425 : Int) * 1099511627776 = (2299943709425 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F01AtanValue.hi))) = q11EdgeS004G012082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082F01.l.lo = N3.frac (2885576601463) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2885576601463 : Int) * 2199023255552 = (2885576601463 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.lo) = q11EdgeS004G012082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082F01.l.hi = N3.frac (2885576601465) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2885576601465 : Int) * 2199023255552 = (2885576601465 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F01LogValue.hi) = q11EdgeS004G012082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082F01.a.lo = N3.frac (1522355598121) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1522355598121 : Int) * 1099511627776 = (1522355598121 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G012082F01AtanValue.lo = q11EdgeS004G012082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082F01.a.hi = N3.frac (1522355598123) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1522355598123 : Int) * 1099511627776 = (1522355598123 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G012082F01AtanValue.hi = q11EdgeS004G012082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082F01_exact : edge (q11EdgeS004G012082X + frequencyEdge 1) q11EdgeS004G012082Y = q11EdgeS004G012082F01 := by
  rw [q11EdgeS004G012082F01U_exact]
  exact q11EdgeS004G012082F01AtU_exact

end Li2Lean.P0.Q11Data
end
