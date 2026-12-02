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
def q11EdgeS000G014082F03U : Rat := ((29534071765174443877989 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082F03LogArgument : Rat := ((872277611735578030487016990427737841118684121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082F03AtanArgument : Rat := ((9844690588391481292663 : Rat) / 42448275850000000000)
theorem q11EdgeS000G014082F03U_exact : q11EdgeS000G014082X + frequencyEdge 3 = q11EdgeS000G014082F03U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 2 + (7 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (29534071765174443877989 : Int) * 5000618474289343805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G014082X + frequencyEdge 3) = N3.frac (29534071765174443877989) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082F03U = N3.frac (29534071765174443877989) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29534071765174443877989 : Int) * 5000618474289343805000 = (29534071765174443877989 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X + frequencyEdge 3) = q11EdgeS000G014082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082F03LogArgument_exact : q11EdgeS000G014082F03U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082F03LogArgument := by
  have hBridge1 : q11EdgeS000G014082F03U = N3.frac (29534071765174443877989) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29534071765174443877989 : Int) * (29534071765174443877989 : Int) * (25006185125403884629324626977491878025000000 : Int) = (872261395030474291248014490427737841118684121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082F03U * q11EdgeS000G014082F03U) = N3.frac (872261395030474291248014490427737841118684121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03U ^ 2) = (q11EdgeS000G014082F03U * q11EdgeS000G014082F03U) := pow_two q11EdgeS000G014082F03U
  have hBridge8 : (q11EdgeS000G014082F03U ^ 2) = N3.frac (872261395030474291248014490427737841118684121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872261395030474291248014490427737841118684121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (872277611735578030487016990427737841118684121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082F03U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (872277611735578030487016990427737841118684121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082F03LogArgument = N3.frac (872277611735578030487016990427737841118684121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872277611735578030487016990427737841118684121 : Int) * 25006185125403884629324626977491878025000000 = (872277611735578030487016990427737841118684121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082F03U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082F03AtanArgument_exact : q11EdgeS000G014082F03U / q11EdgeS000G014082Y = q11EdgeS000G014082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G014082F03U = N3.frac (29534071765174443877989) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29534071765174443877989 : Int) * 1000123694857868761 * (42448275850000000000 : Int) = (9844690588391481292663 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082F03U / q11EdgeS000G014082Y) = N3.frac (9844690588391481292663) (42448275850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082F03AtanArgument = N3.frac (9844690588391481292663) (42448275850000000000) := rfl
  have hInt10 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9844690588391481292663 : Int) * 42448275850000000000 = (9844690588391481292663 : Int) * 42448275850000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082F03U / q11EdgeS000G014082Y) = q11EdgeS000G014082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082F03LogK : Int := 5
def q11EdgeS000G014082F03LogDown : Rat := ((1198552692991 : Rat) / 1099511627776)
def q11EdgeS000G014082F03LogUp : Rat := ((4681846457 : Rat) / 4294967296)
def q11EdgeS000G014082F03LogY : Rat := ((99041065215 : Rat) / 2298064320767)
theorem q11EdgeS000G014082F03LogK_exact : logRed q11EdgeS000G014082F03LogArgument = q11EdgeS000G014082F03LogK := by
  have hBridge1 : q11EdgeS000G014082F03LogArgument = N3.frac (872277611735578030487016990427737841118684121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1295701448848917633577690473474678947122281 : Int) * 872277611735578030487016990427737841118684121 + (-45197272581017397771244969603107890713590656 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082F03LogArgument.num = (872277611735578030487016990427737841118684121 : Int) ∧ q11EdgeS000G014082F03LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (1295701448848917633577690473474678947122281) (-45197272581017397771244969603107890713590656) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872277611735578030487016990427737841118684121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872277611735578030487016990427737841118684121 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872277611735578030487016990427737841118684121 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800197924012924308138388063279740096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872277611735578030487016990427737841118684121 : Int) * 1 * (800197924012924308138388063279740096800000000 : Int) = (872277611735578030487016990427737841118684121 : Int) * 25006185125403884629324626977491878025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082F03LogArgument / pow2z (5 : Int)) = N3.frac (872277611735578030487016990427737841118684121) (800197924012924308138388063279740096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800197924012924308138388063279740096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800197924012924308138388063279740096799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872277611735578030487016990427737841118684121 : Int) * 3 ≤ (4 : Int) * 800197924012924308138388063279740096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583958860844963141092501281835746863843947637 rfl
  have hBridge42 : (q11EdgeS000G014082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800197924012924308138388063279740096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800197924012924308138388063279740096799999999 rfl
  have hInt45 : (2 : Int) * 800197924012924308138388063279740096800000000 ≤ (872277611735578030487016990427737841118684121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016436987180885475184274844723733329756052363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G014082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872277611735578030487016990427737841118684121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G014082F03LogDown_exact : rdn (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK) = q11EdgeS000G014082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogArgument = N3.frac (872277611735578030487016990427737841118684121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800197924012924308138388063279740096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872277611735578030487016990427737841118684121 : Int) * 1 * (800197924012924308138388063279740096800000000 : Int) = (872277611735578030487016990427737841118684121 : Int) * 25006185125403884629324626977491878025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK) = N3.frac (872277611735578030487016990427737841118684121) (800197924012924308138388063279740096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800197924012924308138388063279740096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198552692991 : Int) * 800197924012924308138388063279740096800000000 ≤ (872277611735578030487016990427737841118684121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449105784733694030029231399593421159073744896 rfl
  have hInt18 : (872277611735578030487016990427737841118684121 : Int) * 1099511627776 < ((1198552692991 : Int)+1) * 800197924012924308138388063279740096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351092139279230278109156663686318937726255103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK)) = N3.frac (1198552692991) 1099511627776 := root129_rdn_cert (1198552692991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F03LogDown = N3.frac (1198552692991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198552692991 : Int) * 1099511627776 = (1198552692991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK)) = q11EdgeS000G014082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F03LogUp_exact : rup (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK) = q11EdgeS000G014082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogArgument = N3.frac (872277611735578030487016990427737841118684121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800197924012924308138388063279740096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872277611735578030487016990427737841118684121 : Int) * 1 * (800197924012924308138388063279740096800000000 : Int) = (872277611735578030487016990427737841118684121 : Int) * 25006185125403884629324626977491878025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK) = N3.frac (872277611735578030487016990427737841118684121) (800197924012924308138388063279740096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800197924012924308138388063279740096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198552692992 : Int)-1) * 800197924012924308138388063279740096800000000 < (872277611735578030487016990427737841118684121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449105784733694030029231399593421159073744895 rfl
  have hInt18 : (872277611735578030487016990427737841118684121 : Int) * 1099511627776 ≤ (1198552692992 : Int) * 800197924012924308138388063279740096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351092139279230278109156663686318937726255104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK)) = N3.frac (1198552692992) 1099511627776 := root129_rup_cert (1198552692992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F03LogUp = N3.frac (4681846457) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198552692992 : Int) * 4294967296 = (4681846457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082F03LogArgument / pow2z q11EdgeS000G014082F03LogK)) = q11EdgeS000G014082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F03LogY_exact : logCoordinate q11EdgeS000G014082F03LogDown = q11EdgeS000G014082F03LogY := by
  have hBridge1 : q11EdgeS000G014082F03LogDown = N3.frac (1198552692991) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198552692991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99041065215 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082F03LogDown - (1 : Rat)) = N3.frac (99041065215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198552692991 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298064320767 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082F03LogDown + (1 : Rat)) = N3.frac (2298064320767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99041065215 : Int) * 1099511627776 * (2298064320767 : Int) = (99041065215 : Int) * 1099511627776 * (2298064320767 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082F03LogDown - (1 : Rat)) / (q11EdgeS000G014082F03LogDown + (1 : Rat))) = N3.frac (99041065215) (2298064320767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082F03LogDown = ((q11EdgeS000G014082F03LogDown - (1 : Rat)) / (q11EdgeS000G014082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082F03LogDown = N3.frac (99041065215) (2298064320767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt23 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99041065215 : Int) * 2298064320767 = (99041065215 : Int) * 2298064320767 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082F03LogDown = q11EdgeS000G014082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082F03LogH0 : Rat := ((316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348 : Rat) / 316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573)
def q11EdgeS000G014082F03LogH1 : Rat := ((59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637 : Rat) / 179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871)
def q11EdgeS000G014082F03LogH2 : Rat := ((11356393744844444738587198364692634003612838218399910929394495381911642350688 : Rat) / 56706626242589486136155149125465363626819418552861307248345990638119399304065)
def q11EdgeS000G014082F03LogH3 : Rat := ((307234022470114890178661588262318673902721560005431 : Rat) / 2147531018057532679290653631559002891929949585239117)
def q11EdgeS000G014082F03LogH4 : Rat := ((58180378039595520689117204 : Rat) / 522828862615847013679360611)
def q11EdgeS000G014082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F03LogP1 : Rat := ((9809132598921882996225 : Rat) / 5281099622382293067468289)
def q11EdgeS000G014082F03LogP2 : Rat := ((96219082343231974704474985143828783364250625 : Rat) / 27890013221526398432346151059207829765324020587521)
def q11EdgeS000G014082F03LogP3 : Rat := ((943825737251345723674175679940681445648906154905605551726828890625 : Rat) / 147289938292440223730273114611598347082647840397042356489210365293816621569)
def q11EdgeS000G014082F03LogP4 : Rat := ((9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625 : Rat) / 777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441)
def q11EdgeS000G014082F03LogP5 : Rat := ((90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625 : Rat) / 4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449)
def q11EdgeS000G014082F03LogP6 : Rat := ((890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625 : Rat) / 21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761)
theorem q11EdgeS000G014082F03LogH6_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 6 0 = q11EdgeS000G014082F03LogH6 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082F03LogH5_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 5 1 = q11EdgeS000G014082F03LogH5 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9809132598921882996225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281099622382293067468289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH6)) = q11EdgeS000G014082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 5 0 q11EdgeS000G014082F03LogH6 q11EdgeS000G014082F03LogH5 q11EdgeS000G014082F03LogH6_exact hBridge32
theorem q11EdgeS000G014082F03LogH4_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 4 2 = q11EdgeS000G014082F03LogH4 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH4 = N3.frac (58180378039595520689117204) (522828862615847013679360611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58092095846205223742151179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9809132598921882996225 : Int) * (1 : Int) * (58092095846205223742151179 : Int) = (9809132598921882996225 : Int) * 5281099622382293067468289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH5) = N3.frac (9809132598921882996225) (58092095846205223742151179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58092095846205223742151179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522828862615847013679360611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58092095846205223742151179 + (9809132598921882996225 : Int) * 9) * (522828862615847013679360611 : Int) = (58180378039595520689117204 : Int) * 9 * 58092095846205223742151179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH5)) = N3.frac (58180378039595520689117204) (522828862615847013679360611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522828862615847013679360611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522828862615847013679360611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58180378039595520689117204 : Int) * 522828862615847013679360611 = (58180378039595520689117204 : Int) * 522828862615847013679360611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH5)) = q11EdgeS000G014082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 4 1 q11EdgeS000G014082F03LogH5 q11EdgeS000G014082F03LogH4 q11EdgeS000G014082F03LogH5_exact hBridge32
theorem q11EdgeS000G014082F03LogH3_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 3 3 = q11EdgeS000G014082F03LogH3 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH3 = N3.frac (307234022470114890178661588262318673902721560005431) (2147531018057532679290653631559002891929949585239117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F03LogH4 = N3.frac (58180378039595520689117204) (522828862615847013679360611) := rfl
  have hInt19 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522828862615847013679360611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306790145436790382755807661651286127418564226462731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9809132598921882996225 : Int) * (58180378039595520689117204 : Int) * (306790145436790382755807661651286127418564226462731 : Int) = (63411004760643917550560944433220926308190506100 : Int) * 5281099622382293067468289 * 522828862615847013679360611 := rfl
  have hBridge23 : ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH4) = N3.frac (63411004760643917550560944433220926308190506100) (306790145436790382755807661651286127418564226462731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306790145436790382755807661651286127418564226462731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147531018057532679290653631559002891929949585239117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306790145436790382755807661651286127418564226462731 + (63411004760643917550560944433220926308190506100 : Int) * 7) * (2147531018057532679290653631559002891929949585239117 : Int) = (307234022470114890178661588262318673902721560005431 : Int) * 7 * 306790145436790382755807661651286127418564226462731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH4)) = N3.frac (307234022470114890178661588262318673902721560005431) (2147531018057532679290653631559002891929949585239117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2147531018057532679290653631559002891929949585239117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2147531018057532679290653631559002891929949585239117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307234022470114890178661588262318673902721560005431 : Int) * 2147531018057532679290653631559002891929949585239117 = (307234022470114890178661588262318673902721560005431 : Int) * 2147531018057532679290653631559002891929949585239117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH4)) = q11EdgeS000G014082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 3 2 q11EdgeS000G014082F03LogH4 q11EdgeS000G014082F03LogH3 q11EdgeS000G014082F03LogH4_exact hBridge32
theorem q11EdgeS000G014082F03LogH2_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 2 4 = q11EdgeS000G014082F03LogH2 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH2 = N3.frac (11356393744844444738587198364692634003612838218399910929394495381911642350688) (56706626242589486136155149125465363626819418552861307248345990638119399304065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F03LogH3 = N3.frac (307234022470114890178661588262318673902721560005431) (2147531018057532679290653631559002891929949585239117) := rfl
  have hInt19 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2147531018057532679290653631559002891929949585239117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11341325248517897227231029825093072725363883710572261449669198127623879860813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9809132598921882996225 : Int) * (307234022470114890178661588262318673902721560005431 : Int) * (11341325248517897227231029825093072725363883710572261449669198127623879860813 : Int) = (3013699265309502271233707919912255649790901565529895945059450857552497975 : Int) * 5281099622382293067468289 * 2147531018057532679290653631559002891929949585239117 := rfl
  have hBridge23 : ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH3) = N3.frac (3013699265309502271233707919912255649790901565529895945059450857552497975) (11341325248517897227231029825093072725363883710572261449669198127623879860813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11341325248517897227231029825093072725363883710572261449669198127623879860813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56706626242589486136155149125465363626819418552861307248345990638119399304065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11341325248517897227231029825093072725363883710572261449669198127623879860813 + (3013699265309502271233707919912255649790901565529895945059450857552497975 : Int) * 5) * (56706626242589486136155149125465363626819418552861307248345990638119399304065 : Int) = (11356393744844444738587198364692634003612838218399910929394495381911642350688 : Int) * 5 * 11341325248517897227231029825093072725363883710572261449669198127623879860813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH3)) = N3.frac (11356393744844444738587198364692634003612838218399910929394495381911642350688) (56706626242589486136155149125465363626819418552861307248345990638119399304065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56706626242589486136155149125465363626819418552861307248345990638119399304065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56706626242589486136155149125465363626819418552861307248345990638119399304065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11356393744844444738587198364692634003612838218399910929394495381911642350688 : Int) * 56706626242589486136155149125465363626819418552861307248345990638119399304065 = (11356393744844444738587198364692634003612838218399910929394495381911642350688 : Int) * 56706626242589486136155149125465363626819418552861307248345990638119399304065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH3)) = q11EdgeS000G014082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 2 3 q11EdgeS000G014082F03LogH3 q11EdgeS000G014082F03LogH2 q11EdgeS000G014082F03LogH3_exact hBridge32
theorem q11EdgeS000G014082F03LogH1_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 1 5 = q11EdgeS000G014082F03LogH1 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH1 = N3.frac (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637) (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F03LogH2 = N3.frac (11356393744844444738587198364692634003612838218399910929394495381911642350688) (56706626242589486136155149125465363626819418552861307248345990638119399304065) := rfl
  have hInt19 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56706626242589486136155149125465363626819418552861307248345990638119399304065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59894668487262633125376101710661896368783812134751545073767112150497657320757076489102593959611258957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9809132598921882996225 : Int) * (11356393744844444738587198364692634003612838218399910929394495381911642350688 : Int) * (59894668487262633125376101710661896368783812134751545073767112150497657320757076489102593959611258957 : Int) = (22279274417749240723258664161350802351438641365168946093894944373066654473109927809177371126030560 : Int) * 5281099622382293067468289 * 56706626242589486136155149125465363626819418552861307248345990638119399304065 := rfl
  have hBridge23 : ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH2) = N3.frac (22279274417749240723258664161350802351438641365168946093894944373066654473109927809177371126030560) (59894668487262633125376101710661896368783812134751545073767112150497657320757076489102593959611258957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59894668487262633125376101710661896368783812134751545073767112150497657320757076489102593959611258957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59894668487262633125376101710661896368783812134751545073767112150497657320757076489102593959611258957 + (22279274417749240723258664161350802351438641365168946093894944373066654473109927809177371126030560 : Int) * 3) * (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 : Int) = (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637 : Int) * 3 * 59894668487262633125376101710661896368783812134751545073767112150497657320757076489102593959611258957 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH2)) = N3.frac (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637) (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637 : Int) * 179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 = (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637 : Int) * 179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH2)) = q11EdgeS000G014082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 1 4 q11EdgeS000G014082F03LogH2 q11EdgeS000G014082F03LogH1 q11EdgeS000G014082F03LogH2_exact hBridge32
theorem q11EdgeS000G014082F03LogH0_exact : hsum (q11EdgeS000G014082F03LogY ^ 2) 0 6 = q11EdgeS000G014082F03LogH0 := by
  have hBridge1 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt2 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge6 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge8 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F03LogH0 = N3.frac (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348) (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F03LogH1 = N3.frac (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637) (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871) := rfl
  have hInt19 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9809132598921882996225 : Int) * (59961506310515880847545877703145948775838128058847051912048796983616857284176406272530126072989350637 : Int) * (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) = (196056788743647176704682920913210326487945195026425034529053748931455948956730662326973897765194174391997726844584890781775 : Int) * 5281099622382293067468289 * 179684005461787899376128305131985689106351436404254635221301336451492971962271229467307781878833776871 := rfl
  have hBridge23 : ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH1) = N3.frac (196056788743647176704682920913210326487945195026425034529053748931455948956730662326973897765194174391997726844584890781775) (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 + (196056788743647176704682920913210326487945195026425034529053748931455948956730662326973897765194174391997726844584890781775 : Int) * 1) * (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) = (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348 : Int) * 1 * 316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH1)) = N3.frac (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348) (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348 : Int) * 316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 = (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348 : Int) * 316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F03LogY ^ 2) * q11EdgeS000G014082F03LogH1)) = q11EdgeS000G014082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 0 5 q11EdgeS000G014082F03LogH1 q11EdgeS000G014082F03LogH0 q11EdgeS000G014082F03LogH1_exact hBridge32
theorem q11EdgeS000G014082F03LogP0_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F03LogP0 := by
  have hBridge1 : q11EdgeS000G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082F03LogP1_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F03LogP1 := by
  have hBridge1 : q11EdgeS000G014082F03LogP1 = N3.frac (9809132598921882996225) (5281099622382293067468289) := rfl
  have hBridge2 : q11EdgeS000G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt4 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge8 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge10 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9809132598921882996225 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 1 * 5281099622382293067468289 := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogP0 * (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9809132598921882996225 : Int) * 5281099622382293067468289 = (9809132598921882996225 : Int) * 5281099622382293067468289 := rfl
  have hBridge19 : (q11EdgeS000G014082F03LogP0 * (q11EdgeS000G014082F03LogY ^ 2)) = q11EdgeS000G014082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 0 q11EdgeS000G014082F03LogP0 q11EdgeS000G014082F03LogP1 q11EdgeS000G014082F03LogP0_exact hBridge19
theorem q11EdgeS000G014082F03LogP2_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F03LogP2 := by
  have hBridge1 : q11EdgeS000G014082F03LogP2 = N3.frac (96219082343231974704474985143828783364250625) (27890013221526398432346151059207829765324020587521) := rfl
  have hBridge2 : q11EdgeS000G014082F03LogP1 = N3.frac (9809132598921882996225) (5281099622382293067468289) := rfl
  have hBridge3 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt4 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge8 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge10 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge9.trans hBridge8
  have hInt11 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27890013221526398432346151059207829765324020587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9809132598921882996225 : Int) * (9809132598921882996225 : Int) * (27890013221526398432346151059207829765324020587521 : Int) = (96219082343231974704474985143828783364250625 : Int) * 5281099622382293067468289 * 5281099622382293067468289 := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogP1 * (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (96219082343231974704474985143828783364250625) (27890013221526398432346151059207829765324020587521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27890013221526398432346151059207829765324020587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27890013221526398432346151059207829765324020587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96219082343231974704474985143828783364250625 : Int) * 27890013221526398432346151059207829765324020587521 = (96219082343231974704474985143828783364250625 : Int) * 27890013221526398432346151059207829765324020587521 := rfl
  have hBridge19 : (q11EdgeS000G014082F03LogP1 * (q11EdgeS000G014082F03LogY ^ 2)) = q11EdgeS000G014082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 1 q11EdgeS000G014082F03LogP1 q11EdgeS000G014082F03LogP2 q11EdgeS000G014082F03LogP1_exact hBridge19
theorem q11EdgeS000G014082F03LogP3_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F03LogP3 := by
  have hBridge1 : q11EdgeS000G014082F03LogP3 = N3.frac (943825737251345723674175679940681445648906154905605551726828890625) (147289938292440223730273114611598347082647840397042356489210365293816621569) := rfl
  have hBridge2 : q11EdgeS000G014082F03LogP2 = N3.frac (96219082343231974704474985143828783364250625) (27890013221526398432346151059207829765324020587521) := rfl
  have hBridge3 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt4 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge8 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge10 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge9.trans hBridge8
  have hInt11 : (27890013221526398432346151059207829765324020587521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147289938292440223730273114611598347082647840397042356489210365293816621569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96219082343231974704474985143828783364250625 : Int) * (9809132598921882996225 : Int) * (147289938292440223730273114611598347082647840397042356489210365293816621569 : Int) = (943825737251345723674175679940681445648906154905605551726828890625 : Int) * 27890013221526398432346151059207829765324020587521 * 5281099622382293067468289 := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogP2 * (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (943825737251345723674175679940681445648906154905605551726828890625) (147289938292440223730273114611598347082647840397042356489210365293816621569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147289938292440223730273114611598347082647840397042356489210365293816621569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147289938292440223730273114611598347082647840397042356489210365293816621569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (943825737251345723674175679940681445648906154905605551726828890625 : Int) * 147289938292440223730273114611598347082647840397042356489210365293816621569 = (943825737251345723674175679940681445648906154905605551726828890625 : Int) * 147289938292440223730273114611598347082647840397042356489210365293816621569 := rfl
  have hBridge19 : (q11EdgeS000G014082F03LogP2 * (q11EdgeS000G014082F03LogY ^ 2)) = q11EdgeS000G014082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 2 q11EdgeS000G014082F03LogP2 q11EdgeS000G014082F03LogP3 q11EdgeS000G014082F03LogP2_exact hBridge19
theorem q11EdgeS000G014082F03LogP4_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F03LogP4 := by
  have hBridge1 : q11EdgeS000G014082F03LogP4 = N3.frac (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625) (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441) := rfl
  have hBridge2 : q11EdgeS000G014082F03LogP3 = N3.frac (943825737251345723674175679940681445648906154905605551726828890625) (147289938292440223730273114611598347082647840397042356489210365293816621569) := rfl
  have hBridge3 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt4 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge8 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge10 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge9.trans hBridge8
  have hInt11 : (147289938292440223730273114611598347082647840397042356489210365293816621569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943825737251345723674175679940681445648906154905605551726828890625 : Int) * (9809132598921882996225 : Int) * (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 : Int) = (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625 : Int) * 147289938292440223730273114611598347082647840397042356489210365293816621569 * 5281099622382293067468289 := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogP3 * (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625) (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625 : Int) * 777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 = (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625 : Int) * 777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 := rfl
  have hBridge19 : (q11EdgeS000G014082F03LogP3 * (q11EdgeS000G014082F03LogY ^ 2)) = q11EdgeS000G014082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 3 q11EdgeS000G014082F03LogP3 q11EdgeS000G014082F03LogP4 q11EdgeS000G014082F03LogP3_exact hBridge19
theorem q11EdgeS000G014082F03LogP5_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F03LogP5 := by
  have hBridge1 : q11EdgeS000G014082F03LogP5 = N3.frac (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625) (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449) := rfl
  have hBridge2 : q11EdgeS000G014082F03LogP4 = N3.frac (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625) (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441) := rfl
  have hBridge3 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt4 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge8 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge10 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge9.trans hBridge8
  have hInt11 : (777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9258111806973655156031797184539043066329192668510491125851636090271787334157267812890625 : Int) * (9809132598921882996225 : Int) * (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 : Int) = (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625 : Int) * 777852837496917313316572749489115537256932625126643442516456001954515030139702292066267454020925441 * 5281099622382293067468289 := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogP4 * (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625) (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625 : Int) * 4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 = (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625 : Int) * 4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 := rfl
  have hBridge19 : (q11EdgeS000G014082F03LogP4 * (q11EdgeS000G014082F03LogY ^ 2)) = q11EdgeS000G014082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 4 q11EdgeS000G014082F03LogP4 q11EdgeS000G014082F03LogP5 q11EdgeS000G014082F03LogP4_exact hBridge19
theorem q11EdgeS000G014082F03LogP6_exact : (q11EdgeS000G014082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F03LogP6 := by
  have hBridge1 : q11EdgeS000G014082F03LogP6 = N3.frac (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625) (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761) := rfl
  have hBridge2 : q11EdgeS000G014082F03LogP5 = N3.frac (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625) (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449) := rfl
  have hBridge3 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hInt4 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge8 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge10 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge9.trans hBridge8
  have hInt11 : (4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90814046330248860370241200152269062015509932271190734157012758851664639652923674444240501632801112053212890625 : Int) * (9809132598921882996225 : Int) * (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 : Int) = (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625 : Int) * 4107918326373965196807016963834255206988435001576598352500972027844605480874438591892680767030845925444644690794222700840449 * 5281099622382293067468289 := rfl
  have hBridge15 : (q11EdgeS000G014082F03LogP5 * (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625) (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625 : Int) * 21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 = (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625 : Int) * 21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 := rfl
  have hBridge19 : (q11EdgeS000G014082F03LogP5 * (q11EdgeS000G014082F03LogY ^ 2)) = q11EdgeS000G014082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03LogY ^ 2) 5 q11EdgeS000G014082F03LogP5 q11EdgeS000G014082F03LogP6 q11EdgeS000G014082F03LogP5_exact hBridge19
def q11EdgeS000G014082F03LogPositive : QI := ⟨((3905448299055 : Rat) / 1099511627776), ((3905448299057 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082F03LogPositive_exact : logPos q11EdgeS000G014082F03LogArgument q11EdgeS000G014082F03LogK = q11EdgeS000G014082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082F03LogArgument q11EdgeS000G014082F03LogK q11EdgeS000G014082F03LogDown q11EdgeS000G014082F03LogUp q11EdgeS000G014082F03LogY q11EdgeS000G014082F03LogH0 q11EdgeS000G014082F03LogP6 q11EdgeS000G014082F03LogPositive
    q11EdgeS000G014082F03LogDown_exact q11EdgeS000G014082F03LogUp_exact q11EdgeS000G014082F03LogY_exact q11EdgeS000G014082F03LogH0_exact q11EdgeS000G014082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03LogDown = N3.frac (1198552692991) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082F03LogUp = N3.frac (4681846457) (4294967296) := rfl
  have hBridge6 : q11EdgeS000G014082F03LogY = N3.frac (99041065215) (2298064320767) := rfl
  have hBridge7 : q11EdgeS000G014082F03LogH0 = N3.frac (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348) (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573) := rfl
  have hBridge8 : q11EdgeS000G014082F03LogP6 = N3.frac (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625) (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198552692991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198552692990 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298064320767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298064320766 rfl
  have hInt15 : (0 : Int) * 2298064320767 ≤ (99041065215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99041065215 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G014082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99041065215 : Int) * (316505767919538967330844989136150861264597440316424498177103899892966077976288502238063392959140330433629638917999732855496348 : Int) * (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) = (31347068401442713736147973050089483964585412457101068959582195969130084848632364773814709957370389296813762297234513579093791973462334820 : Int) * 2298064320767 * 316309711130795320154140306215237650938109495121398073142574846144034622027331771575736419061375136259237641191155147964714573 := rfl
  have hBridge21 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0) = N3.frac (31347068401442713736147973050089483964585412457101068959582195969130084848632364773814709957370389296813762297234513579093791973462334820) (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31347068401442713736147973050089483964585412457101068959582195969130084848632364773814709957370389296813762297234513579093791973462334820 : Int) * (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) = (62694136802885427472295946100178967929170824914202137919164391938260169697264729547629419914740778593627524594469027158187583946924669640 : Int) * 1 * 726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) = N3.frac (62694136802885427472295946100178967929170824914202137919164391938260169697264729547629419914740778593627524594469027158187583946924669640) (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49854956364877434137478735986161542508616047035637919788527196862719225339093172902957110732927448917425916376936020135827341975060307506959133962227570936210687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99041065215 : Int) * (890807022298046294840329090784274640305535787357337840478518036406901035109143009329061258996074509631564969982623954997168212890625 : Int) * (49854956364877434137478735986161542508616047035637919788527196862719225339093172902957110732927448917425916376936020135827341975060307506959133962227570936210687 : Int) = (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * 2298064320767 * 21694325922190848929397396003830623754550942514915051150346980988940766862685377195742470090564294718244919414632470750341851576002932480220956021761 := rfl
  have hBridge31 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) = N3.frac (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375) (49854956364877434137478735986161542508616047035637919788527196862719225339093172902957110732927448917425916376936020135827341975060307506959133962227570936210687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298064320767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99041065215 : Int) * (99041065215 : Int) * (5281099622382293067468289 : Int) = (9809132598921882996225 : Int) * 2298064320767 * 2298064320767 := rfl
  have hBridge36 : (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) = N3.frac (9809132598921882996225) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G014082F03LogY ^ 2) = (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogY) := pow_two q11EdgeS000G014082F03LogY
  have hBridge38 : (q11EdgeS000G014082F03LogY ^ 2) = N3.frac (9809132598921882996225) (5281099622382293067468289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5281099622382293067468289 - (9809132598921882996225 : Int) * 1) * (5281099622382293067468289 : Int) = (5271290489783371184472064 : Int) * 1 * 5281099622382293067468289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2)) = N3.frac (5271290489783371184472064) (5281099622382293067468289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49854956364877434137478735986161542508616047035637919788527196862719225339093172902957110732927448917425916376936020135827341975060307506959133962227570936210687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5281099622382293067468289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49762355597487262260390189328799974916349160147628522745975513164545714353548925723182496203439444748744124160556767798126490204225714612979954370779929496256512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271290489783371184472064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * 5281099622382293067468289 * (49762355597487262260390189328799974916349160147628522745975513164545714353548925723182496203439444748744124160556767798126490204225714612979954370779929496256512 : Int) = (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * 49854956364877434137478735986161542508616047035637919788527196862719225339093172902957110732927448917425916376936020135827341975060307506959133962227570936210687 * (5271290489783371184472064 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))) = N3.frac (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375) (49762355597487262260390189328799974916349160147628522745975513164545714353548925723182496203439444748744124160556767798126490204225714612979954370779929496256512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49762355597487262260390189328799974916349160147628522745975513164545714353548925723182496203439444748744124160556767798126490204225714612979954370779929496256512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * (24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 : Int) = (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * 1 * 49762355597487262260390189328799974916349160147628522745975513164545714353548925723182496203439444748744124160556767798126490204225714612979954370779929496256512 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2)))) = N3.frac (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375) (24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G014082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G014082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G014082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G014082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((4681846457 : Int) * 1099511627776 - (1198552692991 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G014082F03LogUp - q11EdgeS000G014082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198552692991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198552692991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198552692991 : Int) = (1 : Int) * 1099511627776 * (1198552692991 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G014082F03LogUp - q11EdgeS000G014082F03LogDown) / q11EdgeS000G014082F03LogDown) = N3.frac (1) (1198552692991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((62694136802885427472295946100178967929170824914202137919164391938260169697264729547629419914740778593627524594469027158187583946924669640 : Int) * 24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 - (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * 726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491) * (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) = (165239503547113794105632772317224278299525079705583704785499133800057909178599243790271651133383956642519646717084090102047877860846646955328061883152990397046605 : Int) * 726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 * 24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) = N3.frac (165239503547113794105632772317224278299525079705583704785499133800057909178599243790271651133383956642519646717084090102047877860846646955328061883152990397046605) (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G014082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((165239503547113794105632772317224278299525079705583704785499133800057909178599243790271651133383956642519646717084090102047877860846646955328061883152990397046605 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712) * (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 : Int) = (648982241251745956896580668513422878671536160244549837994486150089681108960724952595363478660558140465794694638614480646113055956336390412160455526914684901678879294868405279677 : Int) * 1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogK : Rat) * L2.lo)) = N3.frac (648982241251745956896580668513422878671536160244549837994486150089681108960724952595363478660558140465794694638614480646113055956336390412160455526914684901678879294868405279677) (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((62694136802885427472295946100178967929170824914202137919164391938260169697264729547629419914740778593627524594469027158187583946924669640 : Int) * 24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 + (88226476389400762254370151492427000146971237441174469567620171650329629694295637429720909546960220937418971814558576543695762113225394287109375 : Int) * 726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491) * (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) = (165239503547113807692510136284941665472528409539341727419069699740926222592105677941034624054912120819539716948958114464569537302867434684475427319863710611890355 : Int) * 726900061461797126906526748545337500808571237261228963163813848953450452718171764155553511168103924192567023133191215915647177684271437491 * 24881177798743631130195094664399987458174580073814261372987756582272857176774462861591248101719722374372062080278383899063245102112857306489977185389964748128256 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) = N3.frac (165239503547113807692510136284941665472528409539341727419069699740926222592105677941034624054912120819539716948958114464569537302867434684475427319863710611890355) (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198552692991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((165239503547113807692510136284941665472528409539341727419069699740926222592105677941034624054912120819539716948958114464569537302867434684475427319863710611890355 : Int) * 1198552692991 + (1 : Int) * 1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712) * (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) = (165239503548712277832126806295028216017911546890640383173577596063771186008111798143674466375274989241809145230679119812739844745797190497763694500720416298590387 : Int) * 1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 * 1198552692991 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogUp - q11EdgeS000G014082F03LogDown) / q11EdgeS000G014082F03LogDown)) = N3.frac (165239503548712277832126806295028216017911546890640383173577596063771186008111798143674466375274989241809145230679119812739844745797190497763694500720416298590387) (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G014082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((165239503548712277832126806295028216017911546890640383173577596063771186008111798143674466375274989241809145230679119812739844745797190497763694500720416298590387 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712) * (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 : Int) = (648982241251898400185009288606799060817943438174890669136861683726931224112903987842935220265835125710641241673141031208478131142670783087901172650125675422589373452313849046083 : Int) * 1915850690503259597025022289158799034279442665683698125720057256835010002611633640342526103832418622826648780181435560227869872862690012599728243275027285605875712 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogUp - q11EdgeS000G014082F03LogDown) / q11EdgeS000G014082F03LogDown)) + ((q11EdgeS000G014082F03LogK : Rat) * L2.hi)) = N3.frac (648982241251898400185009288606799060817943438174890669136861683726931224112903987842935220265835125710641241673141031208478131142670783087901172650125675422589373452313849046083) (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905448299055 : Int) * 182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 ≤ (648982241251745956896580668513422878671536160244549837994486150089681108960724952595363478660558140465794694638614480646113055956336390412160455526914684901678879294868405279677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149210280419961658351771709540826383389126557413949448069377071228435717262254252258980467570696299815249522189737624523699185568065843983365580560942010724183372770930801508352 rfl
  have hInt114 : (648982241251745956896580668513422878671536160244549837994486150089681108960724952595363478660558140465794694638614480646113055956336390412160455526914684901678879294868405279677 : Int) * 1099511627776 < ((3905448299055 : Int)+1) * 182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33499479340252155146250588238142335547740457059364658463678926318238057706048821656742007846671504027929110563771473551010694580124655570288922620041273807016627229069198491647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogK : Rat) * L2.lo))) = N3.frac (3905448299055) 1099511627776 := root129_rdn_cert (3905448299055 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905448299057 : Int)-1) * 182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 < (648982241251898400185009288606799060817943438174890669136861683726931224112903987842935220265835125710641241673141031208478131142670783087901172650125675422589373452313849046083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134113688863426188907296559066393371894547130770711942505837093097574940732835942100619310064489341237304171752620548948143906975923375092983216919562322846360878286664166801407 rfl
  have hInt118 : (648982241251898400185009288606799060817943438174890669136861683726931224112903987842935220265835125710641241673141031208478131142670783087901172650125675422589373452313849046083 : Int) * 1099511627776 ≤ (3905448299057 : Int) * 182709759760213813498022297778968718936867014473314106533055997546673774968303073915722475417367803843178632753509098074709880148190499553654503180983284531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48596070896787624590725738712575347042319883702602164027218904449098834235467131815103165352878462605874461000888549126565973172267124460671286261420961684839121713335833198592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogUp - q11EdgeS000G014082F03LogDown) / q11EdgeS000G014082F03LogDown)) + ((q11EdgeS000G014082F03LogK : Rat) * L2.hi))) = N3.frac (3905448299057) 1099511627776 := root129_rup_cert (3905448299057 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G014082F03LogPositive.lo = N3.frac (3905448299055) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G014082F03LogPositive.hi = N3.frac (3905448299057) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905448299055 : Int) * 1099511627776 = (3905448299055 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogK : Rat) * L2.lo))) = q11EdgeS000G014082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905448299057 : Int) * 1099511627776 = (3905448299057 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F03LogY * q11EdgeS000G014082F03LogP6) / ((1 : Rat) - (q11EdgeS000G014082F03LogY ^ 2))))) + ((q11EdgeS000G014082F03LogUp - q11EdgeS000G014082F03LogDown) / q11EdgeS000G014082F03LogDown)) + ((q11EdgeS000G014082F03LogK : Rat) * L2.hi))) = q11EdgeS000G014082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G014082F03LogValue : QI := ⟨((3905448299055 : Rat) / 1099511627776), ((3905448299057 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082F03LogValue_exact : logI q11EdgeS000G014082F03LogArgument = q11EdgeS000G014082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082F03LogArgument q11EdgeS000G014082F03LogK q11EdgeS000G014082F03LogPositive q11EdgeS000G014082F03LogValue q11EdgeS000G014082F03LogK_exact q11EdgeS000G014082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03LogArgument = N3.frac (872277611735578030487016990427737841118684121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (872277611735578030487016990427737841118684121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872277611735578030487016990427737841118684120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F03LogPositive.lo = N3.frac (3905448299055) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082F03LogPositive.hi = N3.frac (3905448299057) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082F03LogValue.lo = N3.frac (3905448299055) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082F03LogValue.hi = N3.frac (3905448299057) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905448299055 : Int) * 1099511627776 = (3905448299055 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082F03LogPositive.lo = q11EdgeS000G014082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905448299057 : Int) * 1099511627776 = (3905448299057 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082F03LogPositive.hi = q11EdgeS000G014082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082F03AtanMagnitude : Rat := ((9844690588391481292663 : Rat) / 42448275850000000000)
def q11EdgeS000G014082F03AtanReduced : Rat := ((42448275850000000000 : Rat) / 9844690588391481292663)
def q11EdgeS000G014082F03AtanRatio : Rat := ((42448275850000000000 : Rat) / 9844690588391481292663)
def q11EdgeS000G014082F03AtanDown : Rat := ((1185216855 : Rat) / 274877906944)
def q11EdgeS000G014082F03AtanUp : Rat := ((4740867421 : Rat) / 1099511627776)
def q11EdgeS000G014082F03AtanIndex : Nat := 0
theorem q11EdgeS000G014082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082F03AtanArgument = q11EdgeS000G014082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082F03AtanArgument = N3.frac (9844690588391481292663) (42448275850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (0 : Int) * 42448275850000000000 ≤ (9844690588391481292663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9844690588391481292663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082F03AtanMagnitude = N3.frac (9844690588391481292663) (42448275850000000000) := rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9844690588391481292663 : Int) * 42448275850000000000 = (9844690588391481292663 : Int) * 42448275850000000000 := rfl
  have hBridge11 : q11EdgeS000G014082F03AtanArgument = q11EdgeS000G014082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082F03AtanMagnitude = q11EdgeS000G014082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G014082F03AtanMagnitude = N3.frac (9844690588391481292663) (42448275850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (1 : Int) * 42448275850000000000 < (9844690588391481292663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9802242312541481292662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 42448275850000000000 * (9844690588391481292663 : Int) = (42448275850000000000 : Int) * 1 * (9844690588391481292663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082F03AtanMagnitude) = N3.frac (42448275850000000000) (9844690588391481292663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082F03AtanReduced = N3.frac (42448275850000000000) (9844690588391481292663) := rfl
  have hInt14 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (42448275850000000000 : Int) * 9844690588391481292663 = (42448275850000000000 : Int) * 9844690588391481292663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082F03AtanMagnitude) = q11EdgeS000G014082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082F03AtanIndex_exact : atIdx q11EdgeS000G014082F03AtanReduced = q11EdgeS000G014082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G014082F03AtanReduced = N3.frac (42448275850000000000) (9844690588391481292663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9844690588391481292663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9844690588391481292662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (42448275850000000000 : Int) * 8 < (1 : Int) * 9844690588391481292663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9505104381591481292662 rfl
  have hBridge13 : q11EdgeS000G014082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082F03AtanIndex]
theorem q11EdgeS000G014082F03AtanRatio_exact : (q11EdgeS000G014082F03AtanReduced - (q11EdgeS000G014082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082F03AtanReduced * ((q11EdgeS000G014082F03AtanIndex : Rat) / 4)) = q11EdgeS000G014082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G014082F03AtanReduced = N3.frac (42448275850000000000) (9844690588391481292663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42448275850000000000 : Int) * 1 - (0 : Int) * 9844690588391481292663) * (9844690588391481292663 : Int) = (42448275850000000000 : Int) * 9844690588391481292663 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082F03AtanReduced - ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (42448275850000000000) (9844690588391481292663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42448275850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9844690588391481292663 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082F03AtanReduced * ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082F03AtanReduced * ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42448275850000000000 : Int) * 1 * (9844690588391481292663 : Int) = (42448275850000000000 : Int) * 9844690588391481292663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F03AtanReduced - ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F03AtanReduced * ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (42448275850000000000) (9844690588391481292663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082F03AtanRatio = N3.frac (42448275850000000000) (9844690588391481292663) := rfl
  have hInt35 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9844690588391481292663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (42448275850000000000 : Int) * 9844690588391481292663 = (42448275850000000000 : Int) * 9844690588391481292663 := rfl
  have hBridge38 : ((q11EdgeS000G014082F03AtanReduced - ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F03AtanReduced * ((q11EdgeS000G014082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082F03AtanDown_exact : rdn q11EdgeS000G014082F03AtanRatio = q11EdgeS000G014082F03AtanDown := by
  have hBridge1 : q11EdgeS000G014082F03AtanRatio = N3.frac (42448275850000000000) (9844690588391481292663) := rfl
  have hInt2 : 0 < (9844690588391481292663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4740867420 : Int) * 9844690588391481292663 ≤ (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5632366143674498260540 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 < ((4740867420 : Int)+1) * 9844690588391481292663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4212324444716983032122 rfl
  have hBridge5 : (rdn q11EdgeS000G014082F03AtanRatio) = N3.frac (4740867420) 1099511627776 := root129_rdn_cert (4740867420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4740867420 : Int) * 274877906944 = (1185216855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082F03AtanRatio) = q11EdgeS000G014082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082F03AtanUp_exact : rup q11EdgeS000G014082F03AtanRatio = q11EdgeS000G014082F03AtanUp := by
  have hBridge1 : q11EdgeS000G014082F03AtanRatio = N3.frac (42448275850000000000) (9844690588391481292663) := rfl
  have hInt2 : 0 < (9844690588391481292663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4740867421 : Int)-1) * 9844690588391481292663 < (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5632366143674498260539 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 ≤ (4740867421 : Int) * 9844690588391481292663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4212324444716983032123 rfl
  have hBridge5 : (rup q11EdgeS000G014082F03AtanRatio) = N3.frac (4740867421) 1099511627776 := root129_rup_cert (4740867421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F03AtanUp = N3.frac (4740867421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4740867421 : Int) * 1099511627776 = (4740867421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082F03AtanRatio) = q11EdgeS000G014082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082F03AtanH0 : Rat := ((189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G014082F03AtanH1 : Rat := ((2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G014082F03AtanH2 : Rat := ((33214213220000386493911609741937485784231612080414060961649653917100237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G014082F03AtanH3 : Rat := ((62797990414101691450512312039154896343113062631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G014082F03AtanH4 : Rat := ((831123858334117172791271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G014082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F03AtanP1 : Rat := ((1404738993376091025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G014082F03AtanP2 : Rat := ((1973291639511273504611120109085550625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G014082F03AtanP3 : Rat := ((2771959711324522630342731070043424924037117172245640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G014082F03AtanP4 : Rat := ((3893879894565089785044103111883907023494979945355015295557355159437890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G014082F03AtanP5 : Rat := ((5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G014082F03AtanP6 : Rat := ((7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G014082F03AtanH6_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 6 0 = q11EdgeS000G014082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082F03AtanH5_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 5 1 = q11EdgeS000G014082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1404738993376091025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH6)) = q11EdgeS000G014082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F03AtanDown ^ 2) 5 0 q11EdgeS000G014082F03AtanH6 q11EdgeS000G014082F03AtanH5 q11EdgeS000G014082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ba4061932eb1e30 : q11EdgeS000G014082F03AtanH4 = N3.frac (831123858334117172791271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanH4_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 4 2 = q11EdgeS000G014082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH4 = N3.frac (831123858334117172791271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ba4061932eb1e30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1404738993376091025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1404738993376091025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH5) = N3.frac (-1404738993376091025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1404738993376091025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831123858334117172791271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH5)) = N3.frac (831123858334117172791271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831123858334117172791271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831123858334117172791271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH5)) = q11EdgeS000G014082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F03AtanDown ^ 2) 4 1 q11EdgeS000G014082F03AtanH5 q11EdgeS000G014082F03AtanH4 q11EdgeS000G014082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1abd226cfb6c7f2f : q11EdgeS000G014082F03AtanH3 = N3.frac (62797990414101691450512312039154896343113062631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanH3_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 3 3 = q11EdgeS000G014082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH3 = N3.frac (62797990414101691450512312039154896343113062631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1abd226cfb6c7f2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F03AtanH4 = N3.frac (831123858334117172791271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ba4061932eb1e30
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1404738993376091025 : Int) * (831123858334117172791271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-129723565791902293181516660412808246826975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH4) = N3.frac (-129723565791902293181516660412808246826975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-129723565791902293181516660412808246826975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62797990414101691450512312039154896343113062631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH4)) = N3.frac (62797990414101691450512312039154896343113062631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62797990414101691450512312039154896343113062631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62797990414101691450512312039154896343113062631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH4)) = q11EdgeS000G014082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F03AtanDown ^ 2) 3 2 q11EdgeS000G014082F03AtanH4 q11EdgeS000G014082F03AtanH3 q11EdgeS000G014082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42cafbae1d2f003e : q11EdgeS000G014082F03AtanH2 = N3.frac (33214213220000386493911609741937485784231612080414060961649653917100237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanH2_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 2 4 = q11EdgeS000G014082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH2 = N3.frac (33214213220000386493911609741937485784231612080414060961649653917100237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_42cafbae1d2f003e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F03AtanH3 = N3.frac (62797990414101691450512312039154896343113062631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1abd226cfb6c7f2f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1404738993376091025 : Int) * (62797990414101691450512312039154896343113062631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-88214785840346623630569054139841137869969631184867013998781986775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH3) = N3.frac (-88214785840346623630569054139841137869969631184867013998781986775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-88214785840346623630569054139841137869969631184867013998781986775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214213220000386493911609741937485784231612080414060961649653917100237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH3)) = N3.frac (33214213220000386493911609741937485784231612080414060961649653917100237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214213220000386493911609741937485784231612080414060961649653917100237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214213220000386493911609741937485784231612080414060961649653917100237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH3)) = q11EdgeS000G014082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F03AtanDown ^ 2) 2 3 q11EdgeS000G014082F03AtanH3 q11EdgeS000G014082F03AtanH2 q11EdgeS000G014082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4ce23200ba3764d : q11EdgeS000G014082F03AtanH1 = N3.frac (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanH1_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 1 5 = q11EdgeS000G014082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH1 = N3.frac (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4ce23200ba3764d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F03AtanH2 = N3.frac (33214213220000386493911609741937485784231612080414060961649653917100237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_42cafbae1d2f003e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1404738993376091025 : Int) * (33214213220000386493911609741937485784231612080414060961649653917100237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-9331460088888439575509338231357925443347716909424415768606730614757039287203766832214585 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH2) = N3.frac (-9331460088888439575509338231357925443347716909424415768606730614757039287203766832214585) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-9331460088888439575509338231357925443347716909424415768606730614757039287203766832214585 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH2)) = N3.frac (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH2)) = q11EdgeS000G014082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F03AtanDown ^ 2) 1 4 q11EdgeS000G014082F03AtanH2 q11EdgeS000G014082F03AtanH1 q11EdgeS000G014082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab64d544f3d7f85f : q11EdgeS000G014082F03AtanH0 = N3.frac (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanH0_exact : hsum (-q11EdgeS000G014082F03AtanDown ^ 2) 0 6 = q11EdgeS000G014082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge8 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (-1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F03AtanH0 = N3.frac (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ab64d544f3d7f85f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F03AtanH1 = N3.frac (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4ce23200ba3764d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1404738993376091025 : Int) * (2509600328463820192963998560105659820639079017845705187536419213412753490190569210717448923477 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-1175111146394191391556535944787934185537920728740490772464123410834557519323210593119377542695393796558870497975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH1) = N3.frac (-1175111146394191391556535944787934185537920728740490772464123410834557519323210593119377542695393796558870497975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-1175111146394191391556535944787934185537920728740490772464123410834557519323210593119377542695393796558870497975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH1)) = N3.frac (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F03AtanDown ^ 2)) * q11EdgeS000G014082F03AtanH1)) = q11EdgeS000G014082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F03AtanDown ^ 2) 0 5 q11EdgeS000G014082F03AtanH1 q11EdgeS000G014082F03AtanH0 q11EdgeS000G014082F03AtanH1_exact hBridge33
theorem q11EdgeS000G014082F03AtanP0_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_21b200dc67a92b57 : q11EdgeS000G014082F03AtanP1 = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanP1_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP1 = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21b200dc67a92b57
  have hBridge2 : q11EdgeS000G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge10 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1404738993376091025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03AtanP0 * (q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1404738993376091025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1404738993376091025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F03AtanP0 * (q11EdgeS000G014082F03AtanDown ^ 2)) = q11EdgeS000G014082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03AtanDown ^ 2) 0 q11EdgeS000G014082F03AtanP0 q11EdgeS000G014082F03AtanP1 q11EdgeS000G014082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f286a349e1c1a164 : q11EdgeS000G014082F03AtanP2 = N3.frac (1973291639511273504611120109085550625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanP2_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP2 = N3.frac (1973291639511273504611120109085550625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f286a349e1c1a164
  have hBridge2 : q11EdgeS000G014082F03AtanP1 = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21b200dc67a92b57
  have hBridge3 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge10 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1404738993376091025 : Int) * (1404738993376091025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1973291639511273504611120109085550625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03AtanP1 * (q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (1973291639511273504611120109085550625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1973291639511273504611120109085550625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1973291639511273504611120109085550625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F03AtanP1 * (q11EdgeS000G014082F03AtanDown ^ 2)) = q11EdgeS000G014082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03AtanDown ^ 2) 1 q11EdgeS000G014082F03AtanP1 q11EdgeS000G014082F03AtanP2 q11EdgeS000G014082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e578217fcba1fe58 : q11EdgeS000G014082F03AtanP3 = N3.frac (2771959711324522630342731070043424924037117172245640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanP3_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP3 = N3.frac (2771959711324522630342731070043424924037117172245640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e578217fcba1fe58
  have hBridge2 : q11EdgeS000G014082F03AtanP2 = N3.frac (1973291639511273504611120109085550625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f286a349e1c1a164
  have hBridge3 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge10 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1973291639511273504611120109085550625 : Int) * (1404738993376091025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2771959711324522630342731070043424924037117172245640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03AtanP2 * (q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (2771959711324522630342731070043424924037117172245640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2771959711324522630342731070043424924037117172245640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2771959711324522630342731070043424924037117172245640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F03AtanP2 * (q11EdgeS000G014082F03AtanDown ^ 2)) = q11EdgeS000G014082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03AtanDown ^ 2) 2 q11EdgeS000G014082F03AtanP2 q11EdgeS000G014082F03AtanP3 q11EdgeS000G014082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_81ea3572481f46e5 : q11EdgeS000G014082F03AtanP4 = N3.frac (3893879894565089785044103111883907023494979945355015295557355159437890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanP4_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP4 = N3.frac (3893879894565089785044103111883907023494979945355015295557355159437890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_81ea3572481f46e5
  have hBridge2 : q11EdgeS000G014082F03AtanP3 = N3.frac (2771959711324522630342731070043424924037117172245640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e578217fcba1fe58
  have hBridge3 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge10 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2771959711324522630342731070043424924037117172245640625 : Int) * (1404738993376091025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3893879894565089785044103111883907023494979945355015295557355159437890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03AtanP3 * (q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (3893879894565089785044103111883907023494979945355015295557355159437890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3893879894565089785044103111883907023494979945355015295557355159437890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3893879894565089785044103111883907023494979945355015295557355159437890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F03AtanP3 * (q11EdgeS000G014082F03AtanDown ^ 2)) = q11EdgeS000G014082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03AtanDown ^ 2) 3 q11EdgeS000G014082F03AtanP3 q11EdgeS000G014082F03AtanP4 q11EdgeS000G014082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49463a65cbd1128e : q11EdgeS000G014082F03AtanP5 = N3.frac (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanP5_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP5 = N3.frac (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_49463a65cbd1128e
  have hBridge2 : q11EdgeS000G014082F03AtanP4 = N3.frac (3893879894565089785044103111883907023494979945355015295557355159437890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_81ea3572481f46e5
  have hBridge3 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge10 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3893879894565089785044103111883907023494979945355015295557355159437890625 : Int) * (1404738993376091025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03AtanP4 * (q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F03AtanP4 * (q11EdgeS000G014082F03AtanDown ^ 2)) = q11EdgeS000G014082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03AtanDown ^ 2) 4 q11EdgeS000G014082F03AtanP4 q11EdgeS000G014082F03AtanP5 q11EdgeS000G014082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_014dd8cd2bef34b3 : q11EdgeS000G014082F03AtanP6 = N3.frac (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanP6_exact : (q11EdgeS000G014082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G014082F03AtanP6 = N3.frac (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_014dd8cd2bef34b3
  have hBridge2 : q11EdgeS000G014082F03AtanP5 = N3.frac (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_49463a65cbd1128e
  have hBridge3 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1185216855 : Int) * (1185216855 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1404738993376091025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F03AtanDown ^ 2) = (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanDown) := pow_two q11EdgeS000G014082F03AtanDown
  have hBridge10 : (q11EdgeS000G014082F03AtanDown ^ 2) = N3.frac (1404738993376091025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5469884923418763678371316412450232294644073742464125303783848151808980570808675333994140625 : Int) * (1404738993376091025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F03AtanP5 * (q11EdgeS000G014082F03AtanDown ^ 2)) = N3.frac (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F03AtanP5 * (q11EdgeS000G014082F03AtanDown ^ 2)) = q11EdgeS000G014082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F03AtanDown ^ 2) 5 q11EdgeS000G014082F03AtanP5 q11EdgeS000G014082F03AtanP6 q11EdgeS000G014082F03AtanP5_exact hBridge19
def q11EdgeS000G014082F03AtanSeries : QI := ⟨((220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Rat) / (1001 * 2 ^ 494)), ((220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G014082F03AtanShifted : QI := ⟨((220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Rat) / (1001 * 2 ^ 494)), ((220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G014082F03AtanPositive : QI := ⟨((7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G014082F03AtanValue : QI := ⟨((1722367988137 : Rat) / 1099511627776), ((1722367988139 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8ef6500251faaced : q11EdgeS000G014082F03AtanSeries.lo = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_221e3b4068a8bf2e : q11EdgeS000G014082F03AtanSeries.hi = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanSeries_exact : atser q11EdgeS000G014082F03AtanRatio = q11EdgeS000G014082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082F03AtanRatio q11EdgeS000G014082F03AtanDown q11EdgeS000G014082F03AtanUp q11EdgeS000G014082F03AtanH0 q11EdgeS000G014082F03AtanP6 q11EdgeS000G014082F03AtanSeries
    q11EdgeS000G014082F03AtanDown_exact q11EdgeS000G014082F03AtanUp_exact q11EdgeS000G014082F03AtanH0_exact q11EdgeS000G014082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03AtanDown = N3.frac (1185216855) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082F03AtanUp = N3.frac (4740867421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082F03AtanH0 = N3.frac (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ab64d544f3d7f85f
  have hBridge7 : q11EdgeS000G014082F03AtanP6 = N3.frac (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_014dd8cd2bef34b3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1185216855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185216855 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1185216855 : Int) * (189620979709002037017701323945996353502760707318386221598728697884521701467811002856838036974090961127585338332853577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (224741981212722209502713542496609987940010279345473201238578299304937964192927840540377593426805805431563948442975659707440335 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanH0) = N3.frac (224741981212722209502713542496609987940010279345473201238578299304937964192927840540377593426805805431563948442975659707440335) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1185216855 : Int) * (7683760641206330834340908233341150696352126067587588421842060853665562325252538891419387554716964316650390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) = N3.frac (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) / (13 : Rat)) = N3.frac (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((224741981212722209502713542496609987940010279345473201238578299304937964192927840540377593426805805431563948442975659707440335 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanH0) - ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) / (13 : Rat))) = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((224741981212722209502713542496609987940010279345473201238578299304937964192927840540377593426805805431563948442975659707440335 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9106922621743350837567057254164204770411526830389678986370060671700113000942301225653273003627780862527600111083984375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (220753311869517203381445681204773243937852836783201638771542462326207743409772090350179677991013782672077459104084617629097872806067664578780391054155 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanH0) + ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) / (13 : Rat))) = N3.frac (220753311869517203381445681204773243937852836783201638771542462326207743409772090350179677991013782672077459104084617629097872806067664578780391054155) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4740867421 : Int) * 274877906944 - (1185216855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G014082F03AtanUp - q11EdgeS000G014082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((220753311869517203381445681204773243937852836783201638771542462326207743409772090350179677991013782672077459104084617629097872806067664578780391054155 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanH0) + ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F03AtanUp - q11EdgeS000G014082F03AtanDown)) = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082F03AtanSeries.lo = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ef6500251faaced
  have hBridge52 : q11EdgeS000G014082F03AtanSeries.hi = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_221e3b4068a8bf2e
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanH0) - ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) / (13 : Rat))) = q11EdgeS000G014082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanH0) + ((q11EdgeS000G014082F03AtanDown * q11EdgeS000G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F03AtanUp - q11EdgeS000G014082F03AtanDown)) = q11EdgeS000G014082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aa23e51f34c5e553 : q11EdgeS000G014082F03AtanShifted.lo = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_538b5f1dbfb02286 : q11EdgeS000G014082F03AtanShifted.hi = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanShifted_exact : atanS q11EdgeS000G014082F03AtanReduced = q11EdgeS000G014082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082F03AtanReduced q11EdgeS000G014082F03AtanRatio q11EdgeS000G014082F03AtanIndex q11EdgeS000G014082F03AtanSeries q11EdgeS000G014082F03AtanShifted
    q11EdgeS000G014082F03AtanIndex_exact q11EdgeS000G014082F03AtanRatio_exact q11EdgeS000G014082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03AtanSeries.lo = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ef6500251faaced
  have hBridge5 : q11EdgeS000G014082F03AtanSeries.hi = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_221e3b4068a8bf2e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082F03AtanSeries.lo) = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082F03AtanSeries.hi) = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082F03AtanShifted.lo = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa23e51f34c5e553
  have hBridge17 : q11EdgeS000G014082F03AtanShifted.hi = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_538b5f1dbfb02286
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082F03AtanSeries.lo) = q11EdgeS000G014082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082F03AtanSeries.hi) = q11EdgeS000G014082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1bf81680f99ec7ae : q11EdgeS000G014082F03AtanPositive.lo = N3.frac (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4611851ccb72182a : q11EdgeS000G014082F03AtanPositive.hi = N3.frac (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F03AtanPositive_exact : atanP q11EdgeS000G014082F03AtanMagnitude = q11EdgeS000G014082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082F03AtanMagnitude q11EdgeS000G014082F03AtanReduced q11EdgeS000G014082F03AtanShifted q11EdgeS000G014082F03AtanPositive
    q11EdgeS000G014082F03AtanReduced_exact q11EdgeS000G014082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03AtanMagnitude = N3.frac (9844690588391481292663) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (1 : Int) * 42448275850000000000 < (9844690588391481292663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9802242312541481292662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082F03AtanShifted.lo = N3.frac (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa23e51f34c5e553
  have hBridge24 : q11EdgeS000G014082F03AtanShifted.hi = N3.frac (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_538b5f1dbfb02286
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (220753311916081399414719441040925124366389959272033318902614806540081131530080565703876402550982886145004008168169307813281709229201625297515960376139 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F03AtanShifted.hi) = N3.frac (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (220753311869517203381445681203370777854104360754216311954401174791564368277892079786278688647571965269932344715334013586539194553238414161673457460405 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F03AtanShifted.lo) = N3.frac (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082F03AtanPositive.lo = N3.frac (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bf81680f99ec7ae
  have hBridge46 : q11EdgeS000G014082F03AtanPositive.hi = N3.frac (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4611851ccb72182a
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F03AtanShifted.hi) = q11EdgeS000G014082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F03AtanShifted.lo) = q11EdgeS000G014082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082F03AtanValue_exact : atanI q11EdgeS000G014082F03AtanArgument = q11EdgeS000G014082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082F03AtanArgument q11EdgeS000G014082F03AtanMagnitude q11EdgeS000G014082F03AtanPositive q11EdgeS000G014082F03AtanValue
    q11EdgeS000G014082F03AtanMagnitude_exact q11EdgeS000G014082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03AtanArgument = N3.frac (9844690588391481292663) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (0 : Int) * 42448275850000000000 ≤ (9844690588391481292663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9844690588391481292663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F03AtanPositive.lo = N3.frac (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bf81680f99ec7ae
  have hBridge10 : q11EdgeS000G014082F03AtanPositive.hi = N3.frac (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4611851ccb72182a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1722367988137 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2637538183850761835489136525953767787731736766267277032768552578585243548862452483325679683853955258307355290046714836075930257776804838619439338285709442032894738432 rfl
  have hInt13 : (7648532928569007412242071306985488209827712014536586391278051423493052121104147185777919008919002042968046556461327716297574865553684376121037263138521681939060462757 : Int) * 1099511627776 < ((1722367988137 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2245071658127844763906142891269606387353180016244654407872097603578814436385337181893736580468787652834811519410360210046481341684081995117430140114290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G014082F03AtanPositive.lo) = N3.frac (1722367988137) 1099511627776 := root129_rdn_cert (1722367988137 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1722367988139 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2637538210693193311381275146924230034196772518742041677387145293016434954898728451711805443838479149767351290735159476929143740122852112008956371318469607343075098623 rfl
  have hInt17 : (7648532928573448120048588253274615780570382152326077839384712811580847217918040409176913519302643308424716115452927706929291875088103083712474144793408780597490903899 : Int) * 1099511627776 ≤ (1722367988139 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2245071631285413288014004270299144140888144263769889763253504889147623030349061213507610820484263761374815518721915569193267859338034721727913107081530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G014082F03AtanPositive.hi) = N3.frac (1722367988139) 1099511627776 := root129_rup_cert (1722367988139 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082F03AtanValue.lo = N3.frac (1722367988137) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082F03AtanValue.hi = N3.frac (1722367988139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722367988137 : Int) * 1099511627776 = (1722367988137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082F03AtanPositive.lo) = q11EdgeS000G014082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722367988139 : Int) * 1099511627776 = (1722367988139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082F03AtanPositive.hi) = q11EdgeS000G014082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082F03 : EV := ⟨⟨((5083006158831 : Rat) / 1099511627776), ((2541503079419 : Rat) / 549755813888)⟩, ⟨((3905448299055 : Rat) / 2199023255552), ((3905448299057 : Rat) / 2199023255552)⟩, ⟨((1722367988137 : Rat) / 1099511627776), ((1722367988139 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082F03AtU_exact : edge q11EdgeS000G014082F03U q11EdgeS000G014082Y = q11EdgeS000G014082F03 := by
  refine q11Edge082_exact q11EdgeS000G014082F03U q11EdgeS000G014082Y q11EdgeS000G014082F03LogArgument q11EdgeS000G014082F03AtanArgument q11EdgeS000G014082F03LogValue q11EdgeS000G014082F03AtanValue q11EdgeS000G014082F03
    q11EdgeS000G014082F03LogArgument_exact q11EdgeS000G014082F03AtanArgument_exact q11EdgeS000G014082F03LogValue_exact q11EdgeS000G014082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F03U = N3.frac (29534071765174443877989) (5000618474289343805000) := rfl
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
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (29534071765174443877989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29534071765174443877989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082F03LogValue.lo = N3.frac (3905448299055) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082F03LogValue.hi = N3.frac (3905448299057) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905448299055 : Int) * (2199023255552 : Int) = (3905448299055 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) = N3.frac (3905448299055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905448299057 : Int) * (2199023255552 : Int) = (3905448299057 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) = N3.frac (3905448299057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082F03AtanValue.lo = N3.frac (1722367988137) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082F03AtanValue.hi = N3.frac (1722367988139) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905448299055 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706425043503 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706425043503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29534071765174443877989 : Int) * (1706425043503 : Int) * (10996476317105228023692903055360000 : Int) = (50397679696708524394881211349155467 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) - (1 : Rat))) = N3.frac (50397679696708524394881211349155467) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1722367988137 : Int) * (8590997122738459393510080512 : Int) = (342710397542104235584921875 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.lo) = N3.frac (342710397542104235584921875) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50397679696708524394881211349155467 : Int) * 8590997122738459393510080512 + (342710397542104235584921875 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (50836349005562417816429911349155467 : Int) * 10996476317105228023692903055360000 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.lo)) = N3.frac (50836349005562417816429911349155467) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905448299057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706425043505 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706425043505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29534071765174443877989 : Int) * (1706425043505 : Int) * (2199295263421045604738580611072000 : Int) = (10079535939353518507682312047382289 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) - (1 : Rat))) = N3.frac (10079535939353518507682312047382289) (2199295263421045604738580611072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1722367988139 : Int) * (8590997122738459393510080512 : Int) = (342710397542502188171015625 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.hi) = N3.frac (342710397542502188171015625) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10079535939353518507682312047382289 : Int) * 8590997122738459393510080512 + (342710397542502188171015625 : Int) * 2199295263421045604738580611072000) * (2199295263421045604738580611072000 : Int) = (10167269801124399067854092047382289 : Int) * 2199295263421045604738580611072000 * 8590997122738459393510080512 := rfl
  have hBridge77 : ((q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.hi)) = N3.frac (10167269801124399067854092047382289) (2199295263421045604738580611072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5083006158831 : Int) * 10996476317105228023692903055360000 ≤ (50836349005562417816429911349155467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9666293773434765544606458175291392 rfl
  have hInt80 : (50836349005562417816429911349155467 : Int) * 1099511627776 < ((5083006158831 : Int)+1) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1330182543670462479086444880068607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.lo))) = N3.frac (5083006158831) 1099511627776 := root129_rdn_cert (5083006158831 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199295263421045604738580611072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5083006158838 : Int)-1) * 2199295263421045604738580611072000 < (10167269801124399067854092047382289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1838722997615424855266145299595263 rfl
  have hInt84 : (10167269801124399067854092047382289 : Int) * 1099511627776 ≤ (5083006158838 : Int) * 2199295263421045604738580611072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360572265805620749472435311476736 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.hi))) = N3.frac (5083006158838) 1099511627776 := root129_rup_cert (5083006158838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082F03.g.lo = N3.frac (5083006158831) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5083006158831 : Int) * 1099511627776 = (5083006158831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.lo))) = q11EdgeS000G014082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082F03.g.hi = N3.frac (2541503079419) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5083006158838 : Int) * 549755813888 = (2541503079419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F03AtanValue.hi))) = q11EdgeS000G014082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082F03.l.lo = N3.frac (3905448299055) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905448299055 : Int) * 2199023255552 = (3905448299055 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.lo) = q11EdgeS000G014082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082F03.l.hi = N3.frac (3905448299057) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905448299057 : Int) * 2199023255552 = (3905448299057 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F03LogValue.hi) = q11EdgeS000G014082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082F03.a.lo = N3.frac (1722367988137) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722367988137 : Int) * 1099511627776 = (1722367988137 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082F03AtanValue.lo = q11EdgeS000G014082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082F03.a.hi = N3.frac (1722367988139) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722367988139 : Int) * 1099511627776 = (1722367988139 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082F03AtanValue.hi = q11EdgeS000G014082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082F03_exact : edge (q11EdgeS000G014082X + frequencyEdge 3) q11EdgeS000G014082Y = q11EdgeS000G014082F03 := by
  rw [q11EdgeS000G014082F03U_exact]
  exact q11EdgeS000G014082F03AtU_exact

end Li2Lean.P0.Q11Data
end
