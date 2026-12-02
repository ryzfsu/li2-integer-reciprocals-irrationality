/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P06U : Rat := ((7031288630872396755489 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082P06LogArgument : Rat := ((49455236515739162915200967679127734051629121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082P06AtanArgument : Rat := ((2343762876957465585163 : Rat) / 42448275850000000000)
theorem q11EdgeS000G014082P06U_exact : q11EdgeS000G014082X - pinnedEdge 6 = q11EdgeS000G014082P06U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (32 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (7031288630872396755489 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 6) = N3.frac (7031288630872396755489) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P06U = N3.frac (7031288630872396755489) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031288630872396755489 : Int) * 5000618474289343805000 = (7031288630872396755489 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 6) = q11EdgeS000G014082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P06LogArgument_exact : q11EdgeS000G014082P06U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P06LogArgument := by
  have hBridge1 : q11EdgeS000G014082P06U = N3.frac (7031288630872396755489) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031288630872396755489 : Int) * (7031288630872396755489 : Int) * (25006185125403884629324626977491878025000000 : Int) = (49439019810635423676198467679127734051629121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082P06U * q11EdgeS000G014082P06U) = N3.frac (49439019810635423676198467679127734051629121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06U ^ 2) = (q11EdgeS000G014082P06U * q11EdgeS000G014082P06U) := pow_two q11EdgeS000G014082P06U
  have hBridge8 : (q11EdgeS000G014082P06U ^ 2) = N3.frac (49439019810635423676198467679127734051629121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49439019810635423676198467679127734051629121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (49455236515739162915200967679127734051629121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P06U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (49455236515739162915200967679127734051629121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P06LogArgument = N3.frac (49455236515739162915200967679127734051629121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49455236515739162915200967679127734051629121 : Int) * 25006185125403884629324626977491878025000000 = (49455236515739162915200967679127734051629121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P06U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P06AtanArgument_exact : q11EdgeS000G014082P06U / q11EdgeS000G014082Y = q11EdgeS000G014082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P06U = N3.frac (7031288630872396755489) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031288630872396755489 : Int) * 1000123694857868761 * (42448275850000000000 : Int) = (2343762876957465585163 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P06U / q11EdgeS000G014082Y) = N3.frac (2343762876957465585163) (42448275850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P06AtanArgument = N3.frac (2343762876957465585163) (42448275850000000000) := rfl
  have hInt10 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2343762876957465585163 : Int) * 42448275850000000000 = (2343762876957465585163 : Int) * 42448275850000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P06U / q11EdgeS000G014082Y) = q11EdgeS000G014082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P06LogK : Int := 1
def q11EdgeS000G014082P06LogDown : Rat := ((543631578855 : Rat) / 549755813888)
def q11EdgeS000G014082P06LogUp : Rat := ((1087263157711 : Rat) / 1099511627776)
def q11EdgeS000G014082P06LogY : Rat := ((-6124235033 : Rat) / 1093387392743)
theorem q11EdgeS000G014082P06LogK_exact : logRed q11EdgeS000G014082P06LogArgument = q11EdgeS000G014082P06LogK := by
  have hBridge1 : q11EdgeS000G014082P06LogArgument = N3.frac (49455236515739162915200967679127734051629121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4331090638697739953777191692024720171977281 : Int) * 49455236515739162915200967679127734051629121 + (-8565685282810245289950295716033834840020714 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P06LogArgument.num = (49455236515739162915200967679127734051629121 : Int) ∧ q11EdgeS000G014082P06LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (4331090638697739953777191692024720171977281) (-8565685282810245289950295716033834840020714) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49455236515739162915200967679127734051629121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49455236515739162915200967679127734051629121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49455236515739162915200967679127734051629121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50012370250807769258649253954983756050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49455236515739162915200967679127734051629121 : Int) * 1 * (50012370250807769258649253954983756050000000 : Int) = (49455236515739162915200967679127734051629121 : Int) * 25006185125403884629324626977491878025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P06LogArgument / pow2z (1 : Int)) = N3.frac (49455236515739162915200967679127734051629121) (50012370250807769258649253954983756050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50012370250807769258649253954983756050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50012370250807769258649253954983756049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49455236515739162915200967679127734051629121 : Int) * 3 ≤ (4 : Int) * 50012370250807769258649253954983756050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51683771456013588288994112782551822045112637 rfl
  have hBridge42 : (q11EdgeS000G014082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50012370250807769258649253954983756050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50012370250807769258649253954983756049999999 rfl
  have hInt45 : (2 : Int) * 50012370250807769258649253954983756050000000 ≤ (49455236515739162915200967679127734051629121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48340969045601950228304395127415690054887363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49455236515739162915200967679127734051629121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G014082P06LogDown_exact : rdn (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK) = q11EdgeS000G014082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogArgument = N3.frac (49455236515739162915200967679127734051629121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50012370250807769258649253954983756050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49455236515739162915200967679127734051629121 : Int) * 1 * (50012370250807769258649253954983756050000000 : Int) = (49455236515739162915200967679127734051629121 : Int) * 25006185125403884629324626977491878025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK) = N3.frac (49455236515739162915200967679127734051629121) (50012370250807769258649253954983756050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50012370250807769258649253954983756050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087263157710 : Int) * 50012370250807769258649253954983756050000000 ≤ (49455236515739162915200967679127734051629121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12521778364215842616754932253841809854064896 rfl
  have hInt18 : (49455236515739162915200967679127734051629121 : Int) * 1099511627776 < ((1087263157710 : Int)+1) * 50012370250807769258649253954983756050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37490591886591926641894321701141946195935103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK)) = N3.frac (1087263157710) 1099511627776 := root129_rdn_cert (1087263157710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P06LogDown = N3.frac (543631578855) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087263157710 : Int) * 549755813888 = (543631578855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK)) = q11EdgeS000G014082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P06LogUp_exact : rup (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK) = q11EdgeS000G014082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogArgument = N3.frac (49455236515739162915200967679127734051629121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50012370250807769258649253954983756050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49455236515739162915200967679127734051629121 : Int) * 1 * (50012370250807769258649253954983756050000000 : Int) = (49455236515739162915200967679127734051629121 : Int) * 25006185125403884629324626977491878025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK) = N3.frac (49455236515739162915200967679127734051629121) (50012370250807769258649253954983756050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50012370250807769258649253954983756050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087263157711 : Int)-1) * 50012370250807769258649253954983756050000000 < (49455236515739162915200967679127734051629121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521778364215842616754932253841809854064895 rfl
  have hInt18 : (49455236515739162915200967679127734051629121 : Int) * 1099511627776 ≤ (1087263157711 : Int) * 50012370250807769258649253954983756050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37490591886591926641894321701141946195935104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK)) = N3.frac (1087263157711) 1099511627776 := root129_rup_cert (1087263157711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P06LogUp = N3.frac (1087263157711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087263157711 : Int) * 1099511627776 = (1087263157711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P06LogArgument / pow2z q11EdgeS000G014082P06LogK)) = q11EdgeS000G014082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P06LogY_exact : logCoordinate q11EdgeS000G014082P06LogDown = q11EdgeS000G014082P06LogY := by
  have hBridge1 : q11EdgeS000G014082P06LogDown = N3.frac (543631578855) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((543631578855 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6124235033 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P06LogDown - (1 : Rat)) = N3.frac (-6124235033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((543631578855 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1093387392743 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P06LogDown + (1 : Rat)) = N3.frac (1093387392743) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6124235033 : Int) * 549755813888 * (1093387392743 : Int) = (-6124235033 : Int) * 549755813888 * (1093387392743 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P06LogDown - (1 : Rat)) / (q11EdgeS000G014082P06LogDown + (1 : Rat))) = N3.frac (-6124235033) (1093387392743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P06LogDown = ((q11EdgeS000G014082P06LogDown - (1 : Rat)) / (q11EdgeS000G014082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P06LogDown = N3.frac (-6124235033) (1093387392743) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt23 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6124235033 : Int) * 1093387392743 = (-6124235033 : Int) * 1093387392743 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P06LogDown = q11EdgeS000G014082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P06LogH0 : Rat := ((1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476 : Rat) / 1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255)
def q11EdgeS000G014082P06LogH1 : Rat := ((337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789 : Rat) / 1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495)
def q11EdgeS000G014082P06LogH2 : Rat := ((169156736869598035550616645239737444797484618406080451647535593415971366816 : Rat) / 845764730922706334580649779361021515079785207114367380276872119753254276255)
def q11EdgeS000G014082P06LogH3 : Rat := ((141495308351801517740134188795063656198889136949519 : Rat) / 990442989849156217808805484740820724438992582159893)
def q11EdgeS000G014082P06LogH4 : Rat := ((13150793452995343440304340 : Rat) / 118354103070324197577340851)
def q11EdgeS000G014082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P06LogP1 : Rat := ((37506254739424511089 : Rat) / 1195495990609335329064049)
def q11EdgeS000G014082P06LogP2 : Rat := ((1406719144578603600208308811206683965921 : Rat) / 1429210663562995985294091608572612877978344274401)
def q11EdgeS000G014082P06LogP3 : Rat := ((52760766583390445314297555197919896605593465564070962597969 : Rat) / 1708615618025669362789191473456609121373303448715893697529034585360109649)
def q11EdgeS000G014082P06LogP4 : Rat := ((1978858751723958258735482911350664607433036517562677734630254321630833089378241 : Rat) / 2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801)
def q11EdgeS000G014082P06LogP5 : Rat := ((74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449 : Rat) / 2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249)
def q11EdgeS000G014082P06LogP6 : Rat := ((2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961 : Rat) / 2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201)
theorem q11EdgeS000G014082P06LogH6_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 6 0 = q11EdgeS000G014082P06LogH6 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P06LogH5_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 5 1 = q11EdgeS000G014082P06LogH5 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37506254739424511089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1195495990609335329064049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH6)) = q11EdgeS000G014082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 5 0 q11EdgeS000G014082P06LogH6 q11EdgeS000G014082P06LogH5 q11EdgeS000G014082P06LogH6_exact hBridge32
theorem q11EdgeS000G014082P06LogH4_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 4 2 = q11EdgeS000G014082P06LogH4 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH4 = N3.frac (13150793452995343440304340) (118354103070324197577340851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13150455896702688619704539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37506254739424511089 : Int) * (1 : Int) * (13150455896702688619704539 : Int) = (37506254739424511089 : Int) * 1195495990609335329064049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH5) = N3.frac (37506254739424511089) (13150455896702688619704539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13150455896702688619704539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118354103070324197577340851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13150455896702688619704539 + (37506254739424511089 : Int) * 9) * (118354103070324197577340851 : Int) = (13150793452995343440304340 : Int) * 9 * 13150455896702688619704539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH5)) = N3.frac (13150793452995343440304340) (118354103070324197577340851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118354103070324197577340851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118354103070324197577340851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13150793452995343440304340 : Int) * 118354103070324197577340851 = (13150793452995343440304340 : Int) * 118354103070324197577340851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH5)) = q11EdgeS000G014082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 4 1 q11EdgeS000G014082P06LogH5 q11EdgeS000G014082P06LogH4 q11EdgeS000G014082P06LogH5_exact hBridge32
theorem q11EdgeS000G014082P06LogH3_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 3 3 = q11EdgeS000G014082P06LogH3 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH3 = N3.frac (141495308351801517740134188795063656198889136949519) (990442989849156217808805484740820724438992582159893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P06LogH4 = N3.frac (13150793452995343440304340) (118354103070324197577340851) := rfl
  have hInt19 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118354103070324197577340851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141491855692736602544115069248688674919856083165699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37506254739424511089 : Int) * (13150793452995343440304340 : Int) * (141491855692736602544115069248688674919856083165699 : Int) = (493237009273599431302792339283039861864826260 : Int) * 1195495990609335329064049 * 118354103070324197577340851 := rfl
  have hBridge23 : ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH4) = N3.frac (493237009273599431302792339283039861864826260) (141491855692736602544115069248688674919856083165699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141491855692736602544115069248688674919856083165699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (990442989849156217808805484740820724438992582159893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141491855692736602544115069248688674919856083165699 + (493237009273599431302792339283039861864826260 : Int) * 7) * (990442989849156217808805484740820724438992582159893 : Int) = (141495308351801517740134188795063656198889136949519 : Int) * 7 * 141491855692736602544115069248688674919856083165699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH4)) = N3.frac (141495308351801517740134188795063656198889136949519) (990442989849156217808805484740820724438992582159893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (990442989849156217808805484740820724438992582159893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990442989849156217808805484740820724438992582159893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141495308351801517740134188795063656198889136949519 : Int) * 990442989849156217808805484740820724438992582159893 = (141495308351801517740134188795063656198889136949519 : Int) * 990442989849156217808805484740820724438992582159893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH4)) = q11EdgeS000G014082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 3 2 q11EdgeS000G014082P06LogH4 q11EdgeS000G014082P06LogH3 q11EdgeS000G014082P06LogH4_exact hBridge32
theorem q11EdgeS000G014082P06LogH2_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 2 4 = q11EdgeS000G014082P06LogH2 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH2 = N3.frac (169156736869598035550616645239737444797484618406080451647535593415971366816) (845764730922706334580649779361021515079785207114367380276872119753254276255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P06LogH3 = N3.frac (141495308351801517740134188795063656198889136949519) (990442989849156217808805484740820724438992582159893) := rfl
  have hInt19 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (990442989849156217808805484740820724438992582159893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169152946184541266916129955872204303015957041422873476055374423950650855251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37506254739424511089 : Int) * (141495308351801517740134188795063656198889136949519 : Int) * (169152946184541266916129955872204303015957041422873476055374423950650855251 : Int) = (758137011353726897337873506628356305515396641395118432233893064102313 : Int) * 1195495990609335329064049 * 990442989849156217808805484740820724438992582159893 := rfl
  have hBridge23 : ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH3) = N3.frac (758137011353726897337873506628356305515396641395118432233893064102313) (169152946184541266916129955872204303015957041422873476055374423950650855251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169152946184541266916129955872204303015957041422873476055374423950650855251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (845764730922706334580649779361021515079785207114367380276872119753254276255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169152946184541266916129955872204303015957041422873476055374423950650855251 + (758137011353726897337873506628356305515396641395118432233893064102313 : Int) * 5) * (845764730922706334580649779361021515079785207114367380276872119753254276255 : Int) = (169156736869598035550616645239737444797484618406080451647535593415971366816 : Int) * 5 * 169152946184541266916129955872204303015957041422873476055374423950650855251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH3)) = N3.frac (169156736869598035550616645239737444797484618406080451647535593415971366816) (845764730922706334580649779361021515079785207114367380276872119753254276255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (845764730922706334580649779361021515079785207114367380276872119753254276255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (845764730922706334580649779361021515079785207114367380276872119753254276255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169156736869598035550616645239737444797484618406080451647535593415971366816 : Int) * 845764730922706334580649779361021515079785207114367380276872119753254276255 = (169156736869598035550616645239737444797484618406080451647535593415971366816 : Int) * 845764730922706334580649779361021515079785207114367380276872119753254276255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH3)) = q11EdgeS000G014082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 2 3 q11EdgeS000G014082P06LogH3 q11EdgeS000G014082P06LogH2 q11EdgeS000G014082P06LogH3_exact hBridge32
theorem q11EdgeS000G014082P06LogH1_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 1 5 = q11EdgeS000G014082P06LogH1 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH1 = N3.frac (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789) (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P06LogH2 = N3.frac (169156736869598035550616645239737444797484618406080451647535593415971366816) (845764730922706334580649779361021515079785207114367380276872119753254276255) := rfl
  have hInt19 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (845764730922706334580649779361021515079785207114367380276872119753254276255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37506254739424511089 : Int) * (169156736869598035550616645239737444797484618406080451647535593415971366816 : Int) * (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) = (6344435663920946256475605537959037316743655973137719145840956864979460453858182575943878622624 : Int) * 1195495990609335329064049 * 845764730922706334580649779361021515079785207114367380276872119753254276255 := rfl
  have hBridge23 : ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH2) = N3.frac (6344435663920946256475605537959037316743655973137719145840956864979460453858182575943878622624) (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 + (6344435663920946256475605537959037316743655973137719145840956864979460453858182575943878622624 : Int) * 3) * (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) = (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789 : Int) * 3 * 1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH2)) = N3.frac (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789) (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789 : Int) * 1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 = (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789 : Int) * 1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH2)) = q11EdgeS000G014082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 1 4 q11EdgeS000G014082P06LogH2 q11EdgeS000G014082P06LogH1 q11EdgeS000G014082P06LogH2_exact hBridge32
theorem q11EdgeS000G014082P06LogH0_exact : hsum (q11EdgeS000G014082P06LogY ^ 2) 0 6 = q11EdgeS000G014082P06LogH0 := by
  have hBridge1 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt2 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge6 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge8 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P06LogH0 = N3.frac (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476) (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P06LogH1 = N3.frac (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789) (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495) := rfl
  have hInt19 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37506254739424511089 : Int) * (337042459374623505468362897613350863019279822839992845036984860932251438538232089212767109223574789 : Int) * (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) = (12641200339306766089781938026453884784499642779558966388484038506010370163204998142113898641946489458692056749151335221 : Int) * 1195495990609335329064049 * 1011108344816878753566319266023438711945889237552059121953517059926159377233334693090573496034856495 := rfl
  have hBridge23 : ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH1) = N3.frac (12641200339306766089781938026453884784499642779558966388484038506010370163204998142113898641946489458692056749151335221) (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 + (12641200339306766089781938026453884784499642779558966388484038506010370163204998142113898641946489458692056749151335221 : Int) * 1) * (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) = (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476 : Int) * 1 * 1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH1)) = N3.frac (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476) (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476 : Int) * 1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 = (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476 : Int) * 1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P06LogY ^ 2) * q11EdgeS000G014082P06LogH1)) = q11EdgeS000G014082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 0 5 q11EdgeS000G014082P06LogH1 q11EdgeS000G014082P06LogH0 q11EdgeS000G014082P06LogH1_exact hBridge32
theorem q11EdgeS000G014082P06LogP0_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P06LogP0 := by
  have hBridge1 : q11EdgeS000G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P06LogP1_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P06LogP1 := by
  have hBridge1 : q11EdgeS000G014082P06LogP1 = N3.frac (37506254739424511089) (1195495990609335329064049) := rfl
  have hBridge2 : q11EdgeS000G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt4 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge8 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge10 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37506254739424511089 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1 * 1195495990609335329064049 := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogP0 * (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37506254739424511089 : Int) * 1195495990609335329064049 = (37506254739424511089 : Int) * 1195495990609335329064049 := rfl
  have hBridge19 : (q11EdgeS000G014082P06LogP0 * (q11EdgeS000G014082P06LogY ^ 2)) = q11EdgeS000G014082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 0 q11EdgeS000G014082P06LogP0 q11EdgeS000G014082P06LogP1 q11EdgeS000G014082P06LogP0_exact hBridge19
theorem q11EdgeS000G014082P06LogP2_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P06LogP2 := by
  have hBridge1 : q11EdgeS000G014082P06LogP2 = N3.frac (1406719144578603600208308811206683965921) (1429210663562995985294091608572612877978344274401) := rfl
  have hBridge2 : q11EdgeS000G014082P06LogP1 = N3.frac (37506254739424511089) (1195495990609335329064049) := rfl
  have hBridge3 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt4 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge8 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge10 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge9.trans hBridge8
  have hInt11 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1429210663562995985294091608572612877978344274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37506254739424511089 : Int) * (37506254739424511089 : Int) * (1429210663562995985294091608572612877978344274401 : Int) = (1406719144578603600208308811206683965921 : Int) * 1195495990609335329064049 * 1195495990609335329064049 := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogP1 * (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (1406719144578603600208308811206683965921) (1429210663562995985294091608572612877978344274401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1429210663562995985294091608572612877978344274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1429210663562995985294091608572612877978344274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1406719144578603600208308811206683965921 : Int) * 1429210663562995985294091608572612877978344274401 = (1406719144578603600208308811206683965921 : Int) * 1429210663562995985294091608572612877978344274401 := rfl
  have hBridge19 : (q11EdgeS000G014082P06LogP1 * (q11EdgeS000G014082P06LogY ^ 2)) = q11EdgeS000G014082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 1 q11EdgeS000G014082P06LogP1 q11EdgeS000G014082P06LogP2 q11EdgeS000G014082P06LogP1_exact hBridge19
theorem q11EdgeS000G014082P06LogP3_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P06LogP3 := by
  have hBridge1 : q11EdgeS000G014082P06LogP3 = N3.frac (52760766583390445314297555197919896605593465564070962597969) (1708615618025669362789191473456609121373303448715893697529034585360109649) := rfl
  have hBridge2 : q11EdgeS000G014082P06LogP2 = N3.frac (1406719144578603600208308811206683965921) (1429210663562995985294091608572612877978344274401) := rfl
  have hBridge3 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt4 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge8 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge10 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge9.trans hBridge8
  have hInt11 : (1429210663562995985294091608572612877978344274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1708615618025669362789191473456609121373303448715893697529034585360109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1406719144578603600208308811206683965921 : Int) * (37506254739424511089 : Int) * (1708615618025669362789191473456609121373303448715893697529034585360109649 : Int) = (52760766583390445314297555197919896605593465564070962597969 : Int) * 1429210663562995985294091608572612877978344274401 * 1195495990609335329064049 := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogP2 * (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (52760766583390445314297555197919896605593465564070962597969) (1708615618025669362789191473456609121373303448715893697529034585360109649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1708615618025669362789191473456609121373303448715893697529034585360109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1708615618025669362789191473456609121373303448715893697529034585360109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52760766583390445314297555197919896605593465564070962597969 : Int) * 1708615618025669362789191473456609121373303448715893697529034585360109649 = (52760766583390445314297555197919896605593465564070962597969 : Int) * 1708615618025669362789191473456609121373303448715893697529034585360109649 := rfl
  have hBridge19 : (q11EdgeS000G014082P06LogP2 * (q11EdgeS000G014082P06LogY ^ 2)) = q11EdgeS000G014082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 2 q11EdgeS000G014082P06LogP2 q11EdgeS000G014082P06LogP3 q11EdgeS000G014082P06LogP2_exact hBridge19
theorem q11EdgeS000G014082P06LogP4_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P06LogP4 := by
  have hBridge1 : q11EdgeS000G014082P06LogP4 = N3.frac (1978858751723958258735482911350664607433036517562677734630254321630833089378241) (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801) := rfl
  have hBridge2 : q11EdgeS000G014082P06LogP3 = N3.frac (52760766583390445314297555197919896605593465564070962597969) (1708615618025669362789191473456609121373303448715893697529034585360109649) := rfl
  have hBridge3 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt4 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge8 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge10 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge9.trans hBridge8
  have hInt11 : (1708615618025669362789191473456609121373303448715893697529034585360109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52760766583390445314297555197919896605593465564070962597969 : Int) * (37506254739424511089 : Int) * (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 : Int) = (1978858751723958258735482911350664607433036517562677734630254321630833089378241 : Int) * 1708615618025669362789191473456609121373303448715893697529034585360109649 * 1195495990609335329064049 := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogP3 * (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (1978858751723958258735482911350664607433036517562677734630254321630833089378241) (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1978858751723958258735482911350664607433036517562677734630254321630833089378241 : Int) * 2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 = (1978858751723958258735482911350664607433036517562677734630254321630833089378241 : Int) * 2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 := rfl
  have hBridge19 : (q11EdgeS000G014082P06LogP3 * (q11EdgeS000G014082P06LogY ^ 2)) = q11EdgeS000G014082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 3 q11EdgeS000G014082P06LogP3 q11EdgeS000G014082P06LogP4 q11EdgeS000G014082P06LogP3_exact hBridge19
theorem q11EdgeS000G014082P06LogP5_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P06LogP5 := by
  have hBridge1 : q11EdgeS000G014082P06LogP5 = N3.frac (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449) (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249) := rfl
  have hBridge2 : q11EdgeS000G014082P06LogP4 = N3.frac (1978858751723958258735482911350664607433036517562677734630254321630833089378241) (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801) := rfl
  have hBridge3 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt4 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge8 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge10 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge9.trans hBridge8
  have hInt11 : (2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1978858751723958258735482911350664607433036517562677734630254321630833089378241 : Int) * (37506254739424511089 : Int) * (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 : Int) = (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449 : Int) * 2042643120842179300133978315198866084739170176872846711017206181669008842895625642607219183908801 * 1195495990609335329064049 := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogP4 * (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449) (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449 : Int) * 2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 = (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449 : Int) * 2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 := rfl
  have hBridge19 : (q11EdgeS000G014082P06LogP4 * (q11EdgeS000G014082P06LogY ^ 2)) = q11EdgeS000G014082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 4 q11EdgeS000G014082P06LogP4 q11EdgeS000G014082P06LogP5 q11EdgeS000G014082P06LogP4_exact hBridge19
theorem q11EdgeS000G014082P06LogP6_exact : (q11EdgeS000G014082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P06LogP6 := by
  have hBridge1 : q11EdgeS000G014082P06LogP6 = N3.frac (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961) (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201) := rfl
  have hBridge2 : q11EdgeS000G014082P06LogP5 = N3.frac (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449) (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249) := rfl
  have hBridge3 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hInt4 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge8 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge10 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge9.trans hBridge8
  have hInt11 : (2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74219580435498381345207412239105724936973261605370394340653060514325606041433123280483290419814449 : Int) * (37506254739424511089 : Int) * (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 : Int) = (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961 : Int) * 2441971661212565394369962868738148619617526085660735295679022163671277791318320755397537390391572367193520544840703795249 * 1195495990609335329064049 := rfl
  have hBridge15 : (q11EdgeS000G014082P06LogP5 * (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961) (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961 : Int) * 2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 = (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961 : Int) * 2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 := rfl
  have hBridge19 : (q11EdgeS000G014082P06LogP5 * (q11EdgeS000G014082P06LogY ^ 2)) = q11EdgeS000G014082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06LogY ^ 2) 5 q11EdgeS000G014082P06LogP5 q11EdgeS000G014082P06LogP6 q11EdgeS000G014082P06LogP5_exact hBridge19
def q11EdgeS000G014082P06LogPositive : QI := ⟨((749806180299 : Rat) / 1099511627776), ((749806180301 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P06LogPositive_exact : logPos q11EdgeS000G014082P06LogArgument q11EdgeS000G014082P06LogK = q11EdgeS000G014082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P06LogArgument q11EdgeS000G014082P06LogK q11EdgeS000G014082P06LogDown q11EdgeS000G014082P06LogUp q11EdgeS000G014082P06LogY q11EdgeS000G014082P06LogH0 q11EdgeS000G014082P06LogP6 q11EdgeS000G014082P06LogPositive
    q11EdgeS000G014082P06LogDown_exact q11EdgeS000G014082P06LogUp_exact q11EdgeS000G014082P06LogY_exact q11EdgeS000G014082P06LogH0_exact q11EdgeS000G014082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06LogDown = N3.frac (543631578855) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082P06LogUp = N3.frac (1087263157711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P06LogY = N3.frac (-6124235033) (1093387392743) := rfl
  have hBridge7 : q11EdgeS000G014082P06LogH0 = N3.frac (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476) (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255) := rfl
  have hBridge8 : q11EdgeS000G014082P06LogP6 = N3.frac (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961) (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (543631578855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543631578854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1093387392743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093387392742 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6124235033 : Int) * 1 < (0 : Int) * 1093387392743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124235032 rfl
  have hBridge16 : q11EdgeS000G014082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082P06LogY) = N3.frac (6124235033) (1093387392743) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6124235033) (1093387392743))
  have hInt18 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6124235033 : Int) * (1208788613500559176979221401963410020595459912044843530327504455055788517072731978919923122142470268250251361752897529983476 : Int) * (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) = (-7402905574291621276745794822967690632273967114092129415435100747116234005695943794320810686291654433979097000703051342383971630314708 : Int) * 1093387392743 * 1208775972300219870213131620025383566710675412402063971361115971017282506702568773921781008243828321760792669696148378648255 := rfl
  have hBridge22 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0) = N3.frac (-7402905574291621276745794822967690632273967114092129415435100747116234005695943794320810686291654433979097000703051342383971630314708) (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7402905574291621276745794822967690632273967114092129415435100747116234005695943794320810686291654433979097000703051342383971630314708 : Int) * (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) = (-14805811148583242553491589645935381264547934228184258830870201494232468011391887588641621372583308867958194001406102684767943260629416 : Int) * 1 * 1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) = N3.frac (-14805811148583242553491589645935381264547934228184258830870201494232468011391887588641621372583308867958194001406102684767943260629416) (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3191999433584091148482887662661849621804406706081160399883814586591961168371966589399143328381765250592089542351413544549404511732994592488529343921898870343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6124235033 : Int) * (2783698490467009884071311212353476980539878569081839076237395305620188606670667373511431391802948191369342509922924961 : Int) * (3191999433584091148482887662661849621804406706081160399883814586591961168371966589399143328381765250592089542351413544549404511732994592488529343921898870343 : Int) = (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * 1093387392743 * 2919367330161240072332100102466792708061133124893156338945784575825109961148984867995850798562023392401168424848039042403107848556100289302903201 := rfl
  have hBridge32 : ((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) = N3.frac (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713) (3191999433584091148482887662661849621804406706081160399883814586591961168371966589399143328381765250592089542351413544549404511732994592488529343921898870343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1093387392743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6124235033 : Int) * (-6124235033 : Int) * (1195495990609335329064049 : Int) = (37506254739424511089 : Int) * 1093387392743 * 1093387392743 := rfl
  have hBridge37 : (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) = N3.frac (37506254739424511089) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082P06LogY ^ 2) = (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogY) := pow_two q11EdgeS000G014082P06LogY
  have hBridge39 : (q11EdgeS000G014082P06LogY ^ 2) = N3.frac (37506254739424511089) (1195495990609335329064049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1195495990609335329064049 - (37506254739424511089 : Int) * 1) * (1195495990609335329064049 : Int) = (1195458484354595904552960 : Int) * 1 * 1195495990609335329064049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2)) = N3.frac (1195458484354595904552960) (1195495990609335329064049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3191999433584091148482887662661849621804406706081160399883814586591961168371966589399143328381765250592089542351413544549404511732994592488529343921898870343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1195495990609335329064049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3191899291095262655367519848069288106858834882528464627428030940007558302538274541644434749036856372393822045077496565680947266945098860548475774646846750720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1195458484354595904552960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * 1195495990609335329064049 * (3191899291095262655367519848069288106858834882528464627428030940007558302538274541644434749036856372393822045077496565680947266945098860548475774646846750720 : Int) = (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * 3191999433584091148482887662661849621804406706081160399883814586591961168371966589399143328381765250592089542351413544549404511732994592488529343921898870343 * (1195458484354595904552960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))) = N3.frac (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713) (3191899291095262655367519848069288106858834882528464627428030940007558302538274541644434749036856372393822045077496565680947266945098860548475774646846750720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3191899291095262655367519848069288106858834882528464627428030940007558302538274541644434749036856372393822045077496565680947266945098860548475774646846750720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * (1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 : Int) = (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * 1 * 3191899291095262655367519848069288106858834882528464627428030940007558302538274541644434749036856372393822045077496565680947266945098860548475774646846750720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2)))) = N3.frac (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713) (1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G014082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G014082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G014082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087263157711 : Int) * 549755813888 - (543631578855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G014082P06LogUp - q11EdgeS000G014082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087263157710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (543631578855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1087263157710 : Int) = (1 : Int) * 1099511627776 * (543631578855 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082P06LogUp - q11EdgeS000G014082P06LogDown) / q11EdgeS000G014082P06LogDown) = N3.frac (1) (1087263157710) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14805811148583242553491589645935381264547934228184258830870201494232468011391887588641621372583308867958194001406102684767943260629416 : Int) * 1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 - (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * 1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465) * (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 : Int) = (-589991085177523396255783974232825320540522931053975177220237539037814022385936016171036750283528915170492932998422286791405375086504247782996239504540033241 : Int) * 1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 * 1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) = N3.frac (-589991085177523396255783974232825320540522931053975177220237539037814022385936016171036750283528915170492932998422286791405375086504247782996239504540033241) (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-589991085177523396255783974232825320540522931053975177220237539037814022385936016171036750283528915170492932998422286791405375086504247782996239504540033241 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880) * (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 : Int) = (3425172121049210800744892005515540201652522366742109018947442336194525747444632122172404605931165897756789746797875858758906860955919205550554766341547717873998409846526071 : Int) * 52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogK : Rat) * L2.lo)) = N3.frac (3425172121049210800744892005515540201652522366742109018947442336194525747444632122172404605931165897756789746797875858758906860955919205550554766341547717873998409846526071) (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14805811148583242553491589645935381264547934228184258830870201494232468011391887588641621372583308867958194001406102684767943260629416 : Int) * 1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 + (17048023816627278462786792796940866103581383586336909514761414155348900857039958622348804355655564346268115641446127175986358713 : Int) * 1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465) * (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 : Int) = (-589991085177523396255783973107655748643122552510046852622140376201442705687699988196783416030501458605855663923401199318138128232808615447551845889440358183 : Int) * 1321660408763722192337977829740645905484303397790849012478426812481443273396585093898982347622733237950934388040058061759482265136613465 * 1595949645547631327683759924034644053429417441264232313714015470003779151269137270822217374518428186196911022538748282840473633472549430274237887323423375360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) = N3.frac (-589991085177523396255783973107655748643122552510046852622140376201442705687699988196783416030501458605855663923401199318138128232808615447551845889440358183) (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087263157710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10533267660614366762712815498628650752634155112343933270512502102024942398376305987426634671821626028899612748755738666747125980918826239809970056334594277376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-589991085177523396255783973107655748643122552510046852622140376201442705687699988196783416030501458605855663923401199318138128232808615447551845889440358183 : Int) * 1087263157710 + (1 : Int) * 52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880) * (10533267660614366762712815498628650752634155112343933270512502102024942398376305987426634671821626028899612748755738666747125980918826239809970056334594277376 : Int) = (-117998217025816806001777503131703247337142261412351531360944981639573893133038965590516116052816505804207390742002566478200301208036923863221292605099607611 : Int) * 52666338303071833813564077493143253763170775561719666352562510510124711991881529937133173359108130144498063743778693333735629904594131199049850281672971386880 * 1087263157710 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogUp - q11EdgeS000G014082P06LogDown) / q11EdgeS000G014082P06LogDown)) = N3.frac (-117998217025816806001777503131703247337142261412351531360944981639573893133038965590516116052816505804207390742002566478200301208036923863221292605099607611) (10533267660614366762712815498628650752634155112343933270512502102024942398376305987426634671821626028899612748755738666747125980918826239809970056334594277376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10533267660614366762712815498628650752634155112343933270512502102024942398376305987426634671821626028899612748755738666747125980918826239809970056334594277376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-117998217025816806001777503131703247337142261412351531360944981639573893133038965590516116052816505804207390742002566478200301208036923863221292605099607611 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10533267660614366762712815498628650752634155112343933270512502102024942398376305987426634671821626028899612748755738666747125980918826239809970056334594277376) * (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 : Int) = (3425172121053830338699180754912568258528550017716893943853093753583600475749810163509282512922297481551058274081307635239095415032123345431748442945211746650648824340246409 : Int) * 10533267660614366762712815498628650752634155112343933270512502102024942398376305987426634671821626028899612748755738666747125980918826239809970056334594277376 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogUp - q11EdgeS000G014082P06LogDown) / q11EdgeS000G014082P06LogDown)) + ((q11EdgeS000G014082P06LogK : Rat) * L2.hi)) = N3.frac (3425172121053830338699180754912568258528550017716893943853093753583600475749810163509282512922297481551058274081307635239095415032123345431748442945211746650648824340246409) (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749806180299 : Int) * 5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 ≤ (3425172121049210800744892005515540201652522366742109018947442336194525747444632122172404605931165897756789746797875858758906860955919205550554766341547717873998409846526071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1297574376950825570861166874901376878138919946957206332190627564044699271803821994903547837105502763373444617029581161516818215732077269209247349940689675989466664031748096 rfl
  have hInt115 : (3425172121049210800744892005515540201652522366742109018947442336194525747444632122172404605931165897756789746797875858758906860955919205550554766341547717873998409846526071 : Int) * 1099511627776 < ((749806180299 : Int)+1) * 5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3725079040929407603802765686319102492280656274672858284257060587326752296025455991349539527006219242899640380507907140116599858360228028551701811748398324010533335968251903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogK : Rat) * L2.lo))) = N3.frac (749806180299) 1099511627776 := root129_rdn_cert (749806180299 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749806180301 : Int)-1) * 5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 < (3425172121053830338699180754912568258528550017716893943853093753583600475749810163509282512922297481551058274081307635239095415032123345431748442945211746650648824340246409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1354156654763628326046891626184369463790709639845854870846085850004497623776586702241478566834911489752699492667601767614413929681030583861061674284604856885018428528656383 rfl
  have hInt119 : (3425172121053830338699180754912568258528550017716893943853093753583600475749810163509282512922297481551058274081307635239095415032123345431748442945211746650648824340246409 : Int) * 1099511627776 ≤ (749806180301 : Int) * 5022653417880233174663932561220479370419576221630064616447688151371451567829277986253087364111722006273084997537488301633418074092305297760949161689088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3668496763116604848617040935036109906628866581784209745601602301366953944052691284011608797276810516520385504869886534019004144411274713899887487404483143114981571471343616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogUp - q11EdgeS000G014082P06LogDown) / q11EdgeS000G014082P06LogDown)) + ((q11EdgeS000G014082P06LogK : Rat) * L2.hi))) = N3.frac (749806180301) 1099511627776 := root129_rup_cert (749806180301 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082P06LogPositive.lo = N3.frac (749806180299) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G014082P06LogPositive.hi = N3.frac (749806180301) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749806180299 : Int) * 1099511627776 = (749806180299 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogK : Rat) * L2.lo))) = q11EdgeS000G014082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749806180301 : Int) * 1099511627776 = (749806180301 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082P06LogY * q11EdgeS000G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P06LogY) * q11EdgeS000G014082P06LogP6) / ((1 : Rat) - (q11EdgeS000G014082P06LogY ^ 2))))) + ((q11EdgeS000G014082P06LogUp - q11EdgeS000G014082P06LogDown) / q11EdgeS000G014082P06LogDown)) + ((q11EdgeS000G014082P06LogK : Rat) * L2.hi))) = q11EdgeS000G014082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082P06LogValue : QI := ⟨((749806180299 : Rat) / 1099511627776), ((749806180301 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P06LogValue_exact : logI q11EdgeS000G014082P06LogArgument = q11EdgeS000G014082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P06LogArgument q11EdgeS000G014082P06LogK q11EdgeS000G014082P06LogPositive q11EdgeS000G014082P06LogValue q11EdgeS000G014082P06LogK_exact q11EdgeS000G014082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06LogArgument = N3.frac (49455236515739162915200967679127734051629121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (49455236515739162915200967679127734051629121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49455236515739162915200967679127734051629120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P06LogPositive.lo = N3.frac (749806180299) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082P06LogPositive.hi = N3.frac (749806180301) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082P06LogValue.lo = N3.frac (749806180299) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082P06LogValue.hi = N3.frac (749806180301) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749806180299 : Int) * 1099511627776 = (749806180299 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082P06LogPositive.lo = q11EdgeS000G014082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749806180301 : Int) * 1099511627776 = (749806180301 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082P06LogPositive.hi = q11EdgeS000G014082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P06AtanMagnitude : Rat := ((2343762876957465585163 : Rat) / 42448275850000000000)
def q11EdgeS000G014082P06AtanReduced : Rat := ((42448275850000000000 : Rat) / 2343762876957465585163)
def q11EdgeS000G014082P06AtanRatio : Rat := ((42448275850000000000 : Rat) / 2343762876957465585163)
def q11EdgeS000G014082P06AtanDown : Rat := ((311147443 : Rat) / 17179869184)
def q11EdgeS000G014082P06AtanUp : Rat := ((19913436353 : Rat) / 1099511627776)
def q11EdgeS000G014082P06AtanIndex : Nat := 0
theorem q11EdgeS000G014082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P06AtanArgument = q11EdgeS000G014082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P06AtanArgument = N3.frac (2343762876957465585163) (42448275850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (0 : Int) * 42448275850000000000 ≤ (2343762876957465585163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343762876957465585163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P06AtanMagnitude = N3.frac (2343762876957465585163) (42448275850000000000) := rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343762876957465585163 : Int) * 42448275850000000000 = (2343762876957465585163 : Int) * 42448275850000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P06AtanArgument = q11EdgeS000G014082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P06AtanMagnitude = q11EdgeS000G014082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P06AtanMagnitude = N3.frac (2343762876957465585163) (42448275850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (1 : Int) * 42448275850000000000 < (2343762876957465585163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301314601107465585162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 42448275850000000000 * (2343762876957465585163 : Int) = (42448275850000000000 : Int) * 1 * (2343762876957465585163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P06AtanMagnitude) = N3.frac (42448275850000000000) (2343762876957465585163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P06AtanReduced = N3.frac (42448275850000000000) (2343762876957465585163) := rfl
  have hInt14 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (42448275850000000000 : Int) * 2343762876957465585163 = (42448275850000000000 : Int) * 2343762876957465585163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P06AtanMagnitude) = q11EdgeS000G014082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P06AtanIndex_exact : atIdx q11EdgeS000G014082P06AtanReduced = q11EdgeS000G014082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P06AtanReduced = N3.frac (42448275850000000000) (2343762876957465585163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2343762876957465585163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343762876957465585162 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (42448275850000000000 : Int) * 8 < (1 : Int) * 2343762876957465585163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2004176670157465585162 rfl
  have hBridge13 : q11EdgeS000G014082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P06AtanIndex]
theorem q11EdgeS000G014082P06AtanRatio_exact : (q11EdgeS000G014082P06AtanReduced - (q11EdgeS000G014082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P06AtanReduced * ((q11EdgeS000G014082P06AtanIndex : Rat) / 4)) = q11EdgeS000G014082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P06AtanReduced = N3.frac (42448275850000000000) (2343762876957465585163) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42448275850000000000 : Int) * 1 - (0 : Int) * 2343762876957465585163) * (2343762876957465585163 : Int) = (42448275850000000000 : Int) * 2343762876957465585163 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P06AtanReduced - ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (42448275850000000000) (2343762876957465585163) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42448275850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2343762876957465585163 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P06AtanReduced * ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P06AtanReduced * ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42448275850000000000 : Int) * 1 * (2343762876957465585163 : Int) = (42448275850000000000 : Int) * 2343762876957465585163 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P06AtanReduced - ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P06AtanReduced * ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (42448275850000000000) (2343762876957465585163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P06AtanRatio = N3.frac (42448275850000000000) (2343762876957465585163) := rfl
  have hInt35 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2343762876957465585163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (42448275850000000000 : Int) * 2343762876957465585163 = (42448275850000000000 : Int) * 2343762876957465585163 := rfl
  have hBridge38 : ((q11EdgeS000G014082P06AtanReduced - ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P06AtanReduced * ((q11EdgeS000G014082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P06AtanDown_exact : rdn q11EdgeS000G014082P06AtanRatio = q11EdgeS000G014082P06AtanDown := by
  have hBridge1 : q11EdgeS000G014082P06AtanRatio = N3.frac (42448275850000000000) (2343762876957465585163) := rfl
  have hInt2 : 0 < (2343762876957465585163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19913436352 : Int) * 2343762876957465585163 ≤ (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1645271668226163954624 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 < ((19913436352 : Int)+1) * 2343762876957465585163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698491208731301630538 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P06AtanRatio) = N3.frac (19913436352) 1099511627776 := root129_rdn_cert (19913436352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19913436352 : Int) * 17179869184 = (311147443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P06AtanRatio) = q11EdgeS000G014082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P06AtanUp_exact : rup q11EdgeS000G014082P06AtanRatio = q11EdgeS000G014082P06AtanUp := by
  have hBridge1 : q11EdgeS000G014082P06AtanRatio = N3.frac (42448275850000000000) (2343762876957465585163) := rfl
  have hInt2 : 0 < (2343762876957465585163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19913436353 : Int)-1) * 2343762876957465585163 < (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1645271668226163954623 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 ≤ (19913436353 : Int) * 2343762876957465585163 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698491208731301630539 rfl
  have hBridge5 : (rup q11EdgeS000G014082P06AtanRatio) = N3.frac (19913436353) 1099511627776 := root129_rup_cert (19913436353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P06AtanUp = N3.frac (19913436353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19913436353 : Int) * 1099511627776 = (19913436353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P06AtanRatio) = q11EdgeS000G014082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P06AtanH0 : Rat := ((7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS000G014082P06AtanH1 : Rat := ((8763051087136799593796963682582935800438038055298332440731972587647013229310826219163 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS000G014082P06AtanH2 : Rat := ((17813555478223394052213020562209865515830206236756290516423277533 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS000G014082P06AtanH3 : Rat := ((8621916693962489242272297150604530589265839 : Rat) / (693 * 2 ^ 136))
def q11EdgeS000G014082P06AtanH4 : Rat := ((3245755642391312140175 : Rat) / (99 * 2 ^ 68))
def q11EdgeS000G014082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P06AtanP1 : Rat := ((96812731285438249 : Rat) / (1 * 2 ^ 68))
def q11EdgeS000G014082P06AtanP2 : Rat := ((9372704938946473916571031992186001 : Rat) / (1 * 2 ^ 136))
def q11EdgeS000G014082P06AtanP3 : Rat := ((907397164671924888850041182122104872751284807752249 : Rat) / (1 * 2 ^ 204))
def q11EdgeS000G014082P06AtanP4 : Rat := ((87847597872551625347962836036584726802283085069799745107122580372001 : Rat) / (1 * 2 ^ 272))
def q11EdgeS000G014082P06AtanP5 : Rat := ((8504765886906577304022368544633510949974766859299691951566106581603799514476734066249 : Rat) / (1 * 2 ^ 340))
def q11EdgeS000G014082P06AtanP6 : Rat := ((823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS000G014082P06AtanH6_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 6 0 = q11EdgeS000G014082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P06AtanH5_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 5 1 = q11EdgeS000G014082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-96812731285438249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH6)) = q11EdgeS000G014082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P06AtanDown ^ 2) 5 0 q11EdgeS000G014082P06AtanH6 q11EdgeS000G014082P06AtanH5 q11EdgeS000G014082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5613e87cd811f31 : q11EdgeS000G014082P06AtanH4 = N3.frac (3245755642391312140175) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanH4_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 4 2 = q11EdgeS000G014082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH4 = N3.frac (3245755642391312140175) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_e5613e87cd811f31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-96812731285438249 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-96812731285438249 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH5) = N3.frac (-96812731285438249) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-96812731285438249 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3245755642391312140175 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH5)) = N3.frac (3245755642391312140175) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3245755642391312140175 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3245755642391312140175 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH5)) = q11EdgeS000G014082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P06AtanDown ^ 2) 4 1 q11EdgeS000G014082P06AtanH5 q11EdgeS000G014082P06AtanH4 q11EdgeS000G014082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fd35adf6d8a41209 : q11EdgeS000G014082P06AtanH3 = N3.frac (8621916693962489242272297150604530589265839) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanH3_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 3 3 = q11EdgeS000G014082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH3 = N3.frac (8621916693962489242272297150604530589265839) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_fd35adf6d8a41209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P06AtanH4 = N3.frac (3245755642391312140175) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_e5613e87cd811f31
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-96812731285438249 : Int) * (3245755642391312140175 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-314230468825025106209842878028994553575 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH4) = N3.frac (-314230468825025106209842878028994553575) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-314230468825025106209842878028994553575 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8621916693962489242272297150604530589265839 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH4)) = N3.frac (8621916693962489242272297150604530589265839) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8621916693962489242272297150604530589265839 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8621916693962489242272297150604530589265839 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH4)) = q11EdgeS000G014082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P06AtanDown ^ 2) 3 2 q11EdgeS000G014082P06AtanH4 q11EdgeS000G014082P06AtanH3 q11EdgeS000G014082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b8b0c6d15c148af : q11EdgeS000G014082P06AtanH2 = N3.frac (17813555478223394052213020562209865515830206236756290516423277533) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanH2_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 2 4 = q11EdgeS000G014082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH2 = N3.frac (17813555478223394052213020562209865515830206236756290516423277533) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5b8b0c6d15c148af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P06AtanH3 = N3.frac (8621916693962489242272297150604530589265839) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_fd35adf6d8a41209
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-96812731285438249 : Int) * (8621916693962489242272297150604530589265839 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-834711304058024599251023533789084187196111661463288279675911 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH3) = N3.frac (-834711304058024599251023533789084187196111661463288279675911) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-834711304058024599251023533789084187196111661463288279675911 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17813555478223394052213020562209865515830206236756290516423277533 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH3)) = N3.frac (17813555478223394052213020562209865515830206236756290516423277533) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17813555478223394052213020562209865515830206236756290516423277533 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17813555478223394052213020562209865515830206236756290516423277533 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH3)) = q11EdgeS000G014082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P06AtanDown ^ 2) 2 3 q11EdgeS000G014082P06AtanH3 q11EdgeS000G014082P06AtanH2 q11EdgeS000G014082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b586776f247b7769 : q11EdgeS000G014082P06AtanH1 = N3.frac (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanH1_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 1 5 = q11EdgeS000G014082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH1 = N3.frac (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_b586776f247b7769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P06AtanH2 = N3.frac (17813555478223394052213020562209865515830206236756290516423277533) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5b8b0c6d15c148af
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-96812731285438249 : Int) * (17813555478223394052213020562209865515830206236756290516423277533 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-1724578959751487890452342343487391640008425581437664915852932854683838704860559717 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH2) = N3.frac (-1724578959751487890452342343487391640008425581437664915852932854683838704860559717) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-1724578959751487890452342343487391640008425581437664915852932854683838704860559717 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH2)) = N3.frac (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH2)) = q11EdgeS000G014082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P06AtanDown ^ 2) 1 4 q11EdgeS000G014082P06AtanH2 q11EdgeS000G014082P06AtanH1 q11EdgeS000G014082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d0f1f2edb19e7bd7 : q11EdgeS000G014082P06AtanH0 = N3.frac (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanH0_exact : hsum (-q11EdgeS000G014082P06AtanDown ^ 2) 0 6 = q11EdgeS000G014082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge8 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (-96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P06AtanH0 = N3.frac (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_d0f1f2edb19e7bd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P06AtanH1 = N3.frac (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_b586776f247b7769
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-96812731285438249 : Int) * (8763051087136799593796963682582935800438038055298332440731972587647013229310826219163 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-848374910139542497485049213135987723911142452571807598832879089729674748456672820397892276894176965587 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH1) = N3.frac (-848374910139542497485049213135987723911142452571807598832879089729674748456672820397892276894176965587) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-848374910139542497485049213135987723911142452571807598832879089729674748456672820397892276894176965587 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH1)) = N3.frac (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P06AtanDown ^ 2)) * q11EdgeS000G014082P06AtanH1)) = q11EdgeS000G014082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P06AtanDown ^ 2) 0 5 q11EdgeS000G014082P06AtanH1 q11EdgeS000G014082P06AtanH0 q11EdgeS000G014082P06AtanH1_exact hBridge33
theorem q11EdgeS000G014082P06AtanP0_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f789d0bbb33b6e65 : q11EdgeS000G014082P06AtanP1 = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanP1_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP1 = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f789d0bbb33b6e65
  have hBridge2 : q11EdgeS000G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge10 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (96812731285438249 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06AtanP0 * (q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96812731285438249 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (96812731285438249 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P06AtanP0 * (q11EdgeS000G014082P06AtanDown ^ 2)) = q11EdgeS000G014082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06AtanDown ^ 2) 0 q11EdgeS000G014082P06AtanP0 q11EdgeS000G014082P06AtanP1 q11EdgeS000G014082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1e291e525b776f0 : q11EdgeS000G014082P06AtanP2 = N3.frac (9372704938946473916571031992186001) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanP2_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP2 = N3.frac (9372704938946473916571031992186001) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_e1e291e525b776f0
  have hBridge2 : q11EdgeS000G014082P06AtanP1 = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f789d0bbb33b6e65
  have hBridge3 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge10 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96812731285438249 : Int) * (96812731285438249 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (9372704938946473916571031992186001 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06AtanP1 * (q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (9372704938946473916571031992186001) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9372704938946473916571031992186001 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (9372704938946473916571031992186001 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P06AtanP1 * (q11EdgeS000G014082P06AtanDown ^ 2)) = q11EdgeS000G014082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06AtanDown ^ 2) 1 q11EdgeS000G014082P06AtanP1 q11EdgeS000G014082P06AtanP2 q11EdgeS000G014082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f063a5e78565b44 : q11EdgeS000G014082P06AtanP3 = N3.frac (907397164671924888850041182122104872751284807752249) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanP3_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP3 = N3.frac (907397164671924888850041182122104872751284807752249) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_2f063a5e78565b44
  have hBridge2 : q11EdgeS000G014082P06AtanP2 = N3.frac (9372704938946473916571031992186001) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_e1e291e525b776f0
  have hBridge3 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge10 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9372704938946473916571031992186001 : Int) * (96812731285438249 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (907397164671924888850041182122104872751284807752249 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06AtanP2 * (q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (907397164671924888850041182122104872751284807752249) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (907397164671924888850041182122104872751284807752249 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (907397164671924888850041182122104872751284807752249 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P06AtanP2 * (q11EdgeS000G014082P06AtanDown ^ 2)) = q11EdgeS000G014082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06AtanDown ^ 2) 2 q11EdgeS000G014082P06AtanP2 q11EdgeS000G014082P06AtanP3 q11EdgeS000G014082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4d9144a857a63f1 : q11EdgeS000G014082P06AtanP4 = N3.frac (87847597872551625347962836036584726802283085069799745107122580372001) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanP4_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP4 = N3.frac (87847597872551625347962836036584726802283085069799745107122580372001) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_d4d9144a857a63f1
  have hBridge2 : q11EdgeS000G014082P06AtanP3 = N3.frac (907397164671924888850041182122104872751284807752249) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_2f063a5e78565b44
  have hBridge3 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge10 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (907397164671924888850041182122104872751284807752249 : Int) * (96812731285438249 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (87847597872551625347962836036584726802283085069799745107122580372001 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06AtanP3 * (q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (87847597872551625347962836036584726802283085069799745107122580372001) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87847597872551625347962836036584726802283085069799745107122580372001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (87847597872551625347962836036584726802283085069799745107122580372001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P06AtanP3 * (q11EdgeS000G014082P06AtanDown ^ 2)) = q11EdgeS000G014082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06AtanDown ^ 2) 3 q11EdgeS000G014082P06AtanP3 q11EdgeS000G014082P06AtanP4 q11EdgeS000G014082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98d932d0fa533561 : q11EdgeS000G014082P06AtanP5 = N3.frac (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanP5_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP5 = N3.frac (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_98d932d0fa533561
  have hBridge2 : q11EdgeS000G014082P06AtanP4 = N3.frac (87847597872551625347962836036584726802283085069799745107122580372001) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_d4d9144a857a63f1
  have hBridge3 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge10 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87847597872551625347962836036584726802283085069799745107122580372001 : Int) * (96812731285438249 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06AtanP4 * (q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P06AtanP4 * (q11EdgeS000G014082P06AtanDown ^ 2)) = q11EdgeS000G014082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06AtanDown ^ 2) 4 q11EdgeS000G014082P06AtanP4 q11EdgeS000G014082P06AtanP5 q11EdgeS000G014082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_530948a1c0ca30d3 : q11EdgeS000G014082P06AtanP6 = N3.frac (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanP6_exact : (q11EdgeS000G014082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P06AtanP6 = N3.frac (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_530948a1c0ca30d3
  have hBridge2 : q11EdgeS000G014082P06AtanP5 = N3.frac (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_98d932d0fa533561
  have hBridge3 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (311147443 : Int) * (311147443 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (96812731285438249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P06AtanDown ^ 2) = (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanDown) := pow_two q11EdgeS000G014082P06AtanDown
  have hBridge10 : (q11EdgeS000G014082P06AtanDown ^ 2) = N3.frac (96812731285438249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8504765886906577304022368544633510949974766859299691951566106581603799514476734066249 : Int) * (96812731285438249 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P06AtanP5 * (q11EdgeS000G014082P06AtanDown ^ 2)) = N3.frac (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P06AtanP5 * (q11EdgeS000G014082P06AtanDown ^ 2)) = q11EdgeS000G014082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P06AtanDown ^ 2) 5 q11EdgeS000G014082P06AtanP5 q11EdgeS000G014082P06AtanP6 q11EdgeS000G014082P06AtanP5_exact hBridge19
def q11EdgeS000G014082P06AtanSeries : QI := ⟨((9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Rat) / (45045 * 2 ^ 442)), ((9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G014082P06AtanShifted : QI := ⟨((9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Rat) / (45045 * 2 ^ 442)), ((9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G014082P06AtanPositive : QI := ⟨((15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953 : Rat) / (859165191650390625 * 2 ^ 442)), ((15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS000G014082P06AtanValue : QI := ⟨((853598783347 : Rat) / 549755813888), ((213399695837 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_de60d969589be38f : q11EdgeS000G014082P06AtanSeries.lo = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fef8f428c72d1dae : q11EdgeS000G014082P06AtanSeries.hi = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanSeries_exact : atser q11EdgeS000G014082P06AtanRatio = q11EdgeS000G014082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P06AtanRatio q11EdgeS000G014082P06AtanDown q11EdgeS000G014082P06AtanUp q11EdgeS000G014082P06AtanH0 q11EdgeS000G014082P06AtanP6 q11EdgeS000G014082P06AtanSeries
    q11EdgeS000G014082P06AtanDown_exact q11EdgeS000G014082P06AtanUp_exact q11EdgeS000G014082P06AtanH0_exact q11EdgeS000G014082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06AtanDown = N3.frac (311147443) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G014082P06AtanUp = N3.frac (19913436353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P06AtanH0 = N3.frac (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_d0f1f2edb19e7bd7
  have hBridge7 : q11EdgeS000G014082P06AtanP6 = N3.frac (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_530948a1c0ca30d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (311147443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311147443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (311147443 : Int) * (7759867156735952047084052452956523435967590505465488830829629355749809158890801002924342621909224479198253 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (2414462823838071705620818526815300057270890016646664374457698742679290467526853448281744729262970974815543111017079 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanH0) = N3.frac (2414462823838071705620818526815300057270890016646664374457698742679290467526853448281744729262970974815543111017079) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (311147443 : Int) * (823369614454648373578568236137751123398329273020219971791567942096560461373330806073589739127764558001 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) = N3.frac (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) / (13 : Rat)) = N3.frac (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2414462823838071705620818526815300057270890016646664374457698742679290467526853448281744729262970974815543111017079 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanH0) - ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) / (13 : Rat))) = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2414462823838071705620818526815300057270890016646664374457698742679290467526853448281744729262970974815543111017079 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (256189350181459680903080266275281457815767623772290331520478494144116846651212148702926317160640992528036341443 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (9264107379660011495934788601663436798747889556630665278981416246374498296345491897552985254174516697966772184367884989002531029997430107 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanH0) + ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) / (13 : Rat))) = N3.frac (9264107379660011495934788601663436798747889556630665278981416246374498296345491897552985254174516697966772184367884989002531029997430107) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19913436353 : Int) * 17179869184 - (311147443 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS000G014082P06AtanUp - q11EdgeS000G014082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9264107379660011495934788601663436798747889556630665278981416246374498296345491897552985254174516697966772184367884989002531029997430107 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanH0) + ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P06AtanUp - q11EdgeS000G014082P06AtanDown)) = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P06AtanSeries.lo = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_de60d969589be38f
  have hBridge52 : q11EdgeS000G014082P06AtanSeries.hi = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fef8f428c72d1dae
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanH0) - ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) / (13 : Rat))) = q11EdgeS000G014082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanH0) + ((q11EdgeS000G014082P06AtanDown * q11EdgeS000G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P06AtanUp - q11EdgeS000G014082P06AtanDown)) = q11EdgeS000G014082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_84113b55434d04fa : q11EdgeS000G014082P06AtanShifted.lo = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15a9e90ddcb4ce81 : q11EdgeS000G014082P06AtanShifted.hi = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanShifted_exact : atanS q11EdgeS000G014082P06AtanReduced = q11EdgeS000G014082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P06AtanReduced q11EdgeS000G014082P06AtanRatio q11EdgeS000G014082P06AtanIndex q11EdgeS000G014082P06AtanSeries q11EdgeS000G014082P06AtanShifted
    q11EdgeS000G014082P06AtanIndex_exact q11EdgeS000G014082P06AtanRatio_exact q11EdgeS000G014082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06AtanSeries.lo = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_de60d969589be38f
  have hBridge5 : q11EdgeS000G014082P06AtanSeries.hi = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fef8f428c72d1dae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P06AtanSeries.lo) = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P06AtanSeries.hi) = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P06AtanShifted.lo = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_84113b55434d04fa
  have hBridge17 : q11EdgeS000G014082P06AtanShifted.hi = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_15a9e90ddcb4ce81
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P06AtanSeries.lo) = q11EdgeS000G014082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P06AtanSeries.hi) = q11EdgeS000G014082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb569ca62b7fe673 : q11EdgeS000G014082P06AtanPositive.lo = N3.frac (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f71aa0ecf85f3ee7 : q11EdgeS000G014082P06AtanPositive.hi = N3.frac (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P06AtanPositive_exact : atanP q11EdgeS000G014082P06AtanMagnitude = q11EdgeS000G014082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P06AtanMagnitude q11EdgeS000G014082P06AtanReduced q11EdgeS000G014082P06AtanShifted q11EdgeS000G014082P06AtanPositive
    q11EdgeS000G014082P06AtanReduced_exact q11EdgeS000G014082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06AtanMagnitude = N3.frac (2343762876957465585163) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (1 : Int) * 42448275850000000000 < (2343762876957465585163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301314601107465585162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P06AtanShifted.lo = N3.frac (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_84113b55434d04fa
  have hBridge24 : q11EdgeS000G014082P06AtanShifted.hi = N3.frac (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_15a9e90ddcb4ce81
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (9264107380125281278968487791347640315159392236147391668733385738916326499206985786087979700622886197720787418836006022528580673353917787 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P06AtanShifted.hi) = N3.frac (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (9264107379660011495933013209466679283159231210385377578478752976741756324348054981588566524427223797776260904989961746924311738151230117 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P06AtanShifted.lo) = N3.frac (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P06AtanPositive.lo = N3.frac (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cb569ca62b7fe673
  have hBridge46 : q11EdgeS000G014082P06AtanPositive.hi = N3.frac (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f71aa0ecf85f3ee7
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P06AtanShifted.hi) = q11EdgeS000G014082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P06AtanShifted.lo) = q11EdgeS000G014082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P06AtanValue_exact : atanI q11EdgeS000G014082P06AtanArgument = q11EdgeS000G014082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P06AtanArgument q11EdgeS000G014082P06AtanMagnitude q11EdgeS000G014082P06AtanPositive q11EdgeS000G014082P06AtanValue
    q11EdgeS000G014082P06AtanMagnitude_exact q11EdgeS000G014082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06AtanArgument = N3.frac (2343762876957465585163) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (0 : Int) * 42448275850000000000 ≤ (2343762876957465585163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343762876957465585163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P06AtanPositive.lo = N3.frac (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cb569ca62b7fe673
  have hBridge10 : q11EdgeS000G014082P06AtanPositive.hi = N3.frac (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f71aa0ecf85f3ee7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707197566694 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6372683226969834975305605202939419674723201531800477490868858388950724371943161624275275883698435327269162431073359320903337404040418473099884681494528 rfl
  have hInt13 : (15150212124856576065949239561870171862270280231002977607902191211727503954967823588002039590555407408654786440551569999685187990399927964615852777999953 : Int) * 1099511627776 < ((1707197566694 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3384731333317048255140462525554736998815416285410745761361942603923151941346245109305634047782890242683727185938861295740111106833181526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P06AtanPositive.lo) = N3.frac (1707197566694) 1099511627776 := root129_rdn_cert (1707197566694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707197566696 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6372683280649021478599120707504246209847942555780185814232639843916555718424651911003850578986153633780251782607139856421536977775541221083260540420095 rfl
  have hInt17 : (15150212124865450382843643444170983739512601531593118642930319648602839440103697800266583936572607890807961042429245721536803881493463182498569532273071 : Int) * 1099511627776 ≤ (1707197566696 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3384731279637861751846947020989910463690675261431037437998161148957320594864754822577059352495171936172637834405080760221911533098058778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS000G014082P06AtanPositive.hi) = N3.frac (1707197566696) 1099511627776 := root129_rup_cert (1707197566696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P06AtanValue.lo = N3.frac (853598783347) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G014082P06AtanValue.hi = N3.frac (213399695837) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707197566694 : Int) * 549755813888 = (853598783347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P06AtanPositive.lo) = q11EdgeS000G014082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707197566696 : Int) * 137438953472 = (213399695837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P06AtanPositive.hi) = q11EdgeS000G014082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P06 : EV := ⟨⟨((-487692574209 : Rat) / 549755813888), ((-975385148415 : Rat) / 1099511627776)⟩, ⟨((749806180299 : Rat) / 2199023255552), ((749806180301 : Rat) / 2199023255552)⟩, ⟨((853598783347 : Rat) / 549755813888), ((213399695837 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G014082P06AtU_exact : edge q11EdgeS000G014082P06U q11EdgeS000G014082Y = q11EdgeS000G014082P06 := by
  refine q11Edge082_exact q11EdgeS000G014082P06U q11EdgeS000G014082Y q11EdgeS000G014082P06LogArgument q11EdgeS000G014082P06AtanArgument q11EdgeS000G014082P06LogValue q11EdgeS000G014082P06AtanValue q11EdgeS000G014082P06
    q11EdgeS000G014082P06LogArgument_exact q11EdgeS000G014082P06AtanArgument_exact q11EdgeS000G014082P06LogValue_exact q11EdgeS000G014082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P06U = N3.frac (7031288630872396755489) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (7031288630872396755489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031288630872396755489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P06LogValue.lo = N3.frac (749806180299) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082P06LogValue.hi = N3.frac (749806180301) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749806180299 : Int) * (2199023255552 : Int) = (749806180299 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) = N3.frac (749806180299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749806180301 : Int) * (2199023255552 : Int) = (749806180301 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) = N3.frac (749806180301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P06AtanValue.lo = N3.frac (853598783347) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G014082P06AtanValue.hi = N3.frac (213399695837) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749806180299 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449217075253 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449217075253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (268206739441590927407143976960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031288630872396755489 : Int) * (-1449217075253 : Int) * (268206739441590927407143976960000 : Int) = (-248533257192501598727804272044237 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) - (1 : Rat))) = N3.frac (-248533257192501598727804272044237) (268206739441590927407143976960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (853598783347 : Int) * (4295498561369229696755040256 : Int) = (169845921659708635640390625 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.lo) = N3.frac (169845921659708635640390625) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (268206739441590927407143976960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-248533257192501598727804272044237 : Int) * 4295498561369229696755040256 + (169845921659708635640390625 : Int) * 268206739441590927407143976960000) * (10996476317105228023692903055360000 : Int) = (-9755057985443711440600575153813717 : Int) * 268206739441590927407143976960000 * 4295498561369229696755040256 := rfl
  have hBridge57 : ((q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.lo)) = N3.frac (-9755057985443711440600575153813717) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749806180301 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449217075251 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449217075251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031288630872396755489 : Int) * (-1449217075251 : Int) * (10996476317105228023692903055360000 : Int) = (-10189863544878502970578230360302739 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189863544878502970578230360302739) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073874640342307424188760064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (213399695837 : Int) * (1073874640342307424188760064 : Int) = (42461480414976902983359375 : Int) * 1000123694857868761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.hi) = N3.frac (42461480414976902983359375) (1073874640342307424188760064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073874640342307424188760064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (646851548065013413158406062080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189863544878502970578230360302739 : Int) * 1073874640342307424188760064 + (42461480414976902983359375 : Int) * 10996476317105228023692903055360000) * (646851548065013413158406062080000 : Int) = (-573826940319361146119331197664867 : Int) * 10996476317105228023692903055360000 * 1073874640342307424188760064 := rfl
  have hBridge77 : ((q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.hi)) = N3.frac (-573826940319361146119331197664867) (646851548065013413158406062080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-975385148418 : Int) * 10996476317105228023692903055360000 ≤ (-9755057985443711440600575153813717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10222388335862744694057717473476608 rfl
  have hInt80 : (-9755057985443711440600575153813717 : Int) * 1099511627776 < ((-975385148418 : Int)+1) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774087981242483329635185581883391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.lo))) = N3.frac (-975385148418) 1099511627776 := root129_rdn_cert (-975385148418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (646851548065013413158406062080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-975385148415 : Int)-1) * 646851548065013413158406062080000 < (-573826940319361146119331197664867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250086552467793494937384368734207 rfl
  have hInt84 : (-573826940319361146119331197664867 : Int) * 1099511627776 ≤ (-975385148415 : Int) * 646851548065013413158406062080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396764995597219918221021693345792 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.hi))) = N3.frac (-975385148415) 1099511627776 := root129_rup_cert (-975385148415 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P06.g.lo = N3.frac (-487692574209) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-975385148418 : Int) * 549755813888 = (-487692574209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.lo))) = q11EdgeS000G014082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P06.g.hi = N3.frac (-975385148415) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-975385148415 : Int) * 1099511627776 = (-975385148415 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P06AtanValue.hi))) = q11EdgeS000G014082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P06.l.lo = N3.frac (749806180299) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749806180299 : Int) * 2199023255552 = (749806180299 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.lo) = q11EdgeS000G014082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P06.l.hi = N3.frac (749806180301) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749806180301 : Int) * 2199023255552 = (749806180301 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P06LogValue.hi) = q11EdgeS000G014082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P06.a.lo = N3.frac (853598783347) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853598783347 : Int) * 549755813888 = (853598783347 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G014082P06AtanValue.lo = q11EdgeS000G014082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P06.a.hi = N3.frac (213399695837) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213399695837 : Int) * 137438953472 = (213399695837 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G014082P06AtanValue.hi = q11EdgeS000G014082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P06_exact : edge (q11EdgeS000G014082X - pinnedEdge 6) q11EdgeS000G014082Y = q11EdgeS000G014082P06 := by
  rw [q11EdgeS000G014082P06U_exact]
  exact q11EdgeS000G014082P06AtU_exact

end Li2Lean.P0.Q11Data
end
