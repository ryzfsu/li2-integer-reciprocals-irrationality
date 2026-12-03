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
def q11EdgeS000G014082F00U : Rat := ((14532216342306412462989 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082F00LogArgument : Rat := ((211201528524701304607178820529950985294814121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082F00AtanArgument : Rat := ((4844072114102137487663 : Rat) / 42448275850000000000)
theorem q11EdgeS000G014082F00U_exact : q11EdgeS000G014082X + frequencyEdge 0 = q11EdgeS000G014082F00U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 2 + (1 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (14532216342306412462989 : Int) * 5000618474289343805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G014082X + frequencyEdge 0) = N3.frac (14532216342306412462989) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082F00U = N3.frac (14532216342306412462989) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532216342306412462989 : Int) * 5000618474289343805000 = (14532216342306412462989 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X + frequencyEdge 0) = q11EdgeS000G014082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082F00LogArgument_exact : q11EdgeS000G014082F00U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082F00LogArgument := by
  have hBridge1 : q11EdgeS000G014082F00U = N3.frac (14532216342306412462989) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532216342306412462989 : Int) * (14532216342306412462989 : Int) * (25006185125403884629324626977491878025000000 : Int) = (211185311819597565368176320529950985294814121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082F00U * q11EdgeS000G014082F00U) = N3.frac (211185311819597565368176320529950985294814121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00U ^ 2) = (q11EdgeS000G014082F00U * q11EdgeS000G014082F00U) := pow_two q11EdgeS000G014082F00U
  have hBridge8 : (q11EdgeS000G014082F00U ^ 2) = N3.frac (211185311819597565368176320529950985294814121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211185311819597565368176320529950985294814121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (211201528524701304607178820529950985294814121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082F00U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (211201528524701304607178820529950985294814121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082F00LogArgument = N3.frac (211201528524701304607178820529950985294814121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211201528524701304607178820529950985294814121 : Int) * 25006185125403884629324626977491878025000000 = (211201528524701304607178820529950985294814121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082F00U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082F00AtanArgument_exact : q11EdgeS000G014082F00U / q11EdgeS000G014082Y = q11EdgeS000G014082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G014082F00U = N3.frac (14532216342306412462989) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532216342306412462989 : Int) * 1000123694857868761 * (42448275850000000000 : Int) = (4844072114102137487663 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082F00U / q11EdgeS000G014082Y) = N3.frac (4844072114102137487663) (42448275850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082F00AtanArgument = N3.frac (4844072114102137487663) (42448275850000000000) := rfl
  have hInt10 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4844072114102137487663 : Int) * 42448275850000000000 = (4844072114102137487663 : Int) * 42448275850000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082F00U / q11EdgeS000G014082Y) = q11EdgeS000G014082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082F00LogK : Int := 3
def q11EdgeS000G014082F00LogDown : Rat := ((1160805492983 : Rat) / 1099511627776)
def q11EdgeS000G014082F00LogUp : Rat := ((145100686623 : Rat) / 137438953472)
def q11EdgeS000G014082F00LogY : Rat := ((61293865207 : Rat) / 2260317120759)
theorem q11EdgeS000G014082F00LogK_exact : logRed q11EdgeS000G014082F00LogArgument = q11EdgeS000G014082F00LogK := by
  have hBridge1 : q11EdgeS000G014082F00LogArgument = N3.frac (211201528524701304607178820529950985294814121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-848403278819181591176746543740606573807719 : Int) * 211201528524701304607178820529950985294814121 + (7165589968777191612789078315896819009682532 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082F00LogArgument.num = (211201528524701304607178820529950985294814121 : Int) ∧ q11EdgeS000G014082F00LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (-848403278819181591176746543740606573807719) (7165589968777191612789078315896819009682532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211201528524701304607178820529950985294814121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211201528524701304607178820529950985294814121 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211201528524701304607178820529950985294814121 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200049481003231077034597015819935024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211201528524701304607178820529950985294814121 : Int) * 1 * (200049481003231077034597015819935024200000000 : Int) = (211201528524701304607178820529950985294814121 : Int) * 25006185125403884629324626977491878025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082F00LogArgument / pow2z (3 : Int)) = N3.frac (211201528524701304607178820529950985294814121) (200049481003231077034597015819935024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200049481003231077034597015819935024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200049481003231077034597015819935024199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211201528524701304607178820529950985294814121 : Int) * 3 ≤ (4 : Int) * 200049481003231077034597015819935024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166593338438820394316851601689887140915557637 rfl
  have hBridge42 : (q11EdgeS000G014082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200049481003231077034597015819935024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200049481003231077034597015819935024199999999 rfl
  have hInt45 : (2 : Int) * 200049481003231077034597015819935024200000000 ≤ (211201528524701304607178820529950985294814121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233505623567641759752342429949982907484442363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G014082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211201528524701304607178820529950985294814121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G014082F00LogDown_exact : rdn (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK) = q11EdgeS000G014082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogArgument = N3.frac (211201528524701304607178820529950985294814121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200049481003231077034597015819935024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211201528524701304607178820529950985294814121 : Int) * 1 * (200049481003231077034597015819935024200000000 : Int) = (211201528524701304607178820529950985294814121 : Int) * 25006185125403884629324626977491878025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK) = N3.frac (211201528524701304607178820529950985294814121) (200049481003231077034597015819935024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200049481003231077034597015819935024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160805492983 : Int) * 200049481003231077034597015819935024200000000 ≤ (211201528524701304607178820529950985294814121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24683459818554520397849077487078243460624896 rfl
  have hInt18 : (211201528524701304607178820529950985294814121 : Int) * 1099511627776 < ((1160805492983 : Int)+1) * 200049481003231077034597015819935024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175366021184676556636747938332856780739375103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK)) = N3.frac (1160805492983) 1099511627776 := root129_rdn_cert (1160805492983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F00LogDown = N3.frac (1160805492983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160805492983 : Int) * 1099511627776 = (1160805492983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK)) = q11EdgeS000G014082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F00LogUp_exact : rup (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK) = q11EdgeS000G014082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogArgument = N3.frac (211201528524701304607178820529950985294814121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200049481003231077034597015819935024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211201528524701304607178820529950985294814121 : Int) * 1 * (200049481003231077034597015819935024200000000 : Int) = (211201528524701304607178820529950985294814121 : Int) * 25006185125403884629324626977491878025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK) = N3.frac (211201528524701304607178820529950985294814121) (200049481003231077034597015819935024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200049481003231077034597015819935024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160805492984 : Int)-1) * 200049481003231077034597015819935024200000000 < (211201528524701304607178820529950985294814121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24683459818554520397849077487078243460624895 rfl
  have hInt18 : (211201528524701304607178820529950985294814121 : Int) * 1099511627776 ≤ (1160805492984 : Int) * 200049481003231077034597015819935024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175366021184676556636747938332856780739375104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK)) = N3.frac (1160805492984) 1099511627776 := root129_rup_cert (1160805492984 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F00LogUp = N3.frac (145100686623) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160805492984 : Int) * 137438953472 = (145100686623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082F00LogArgument / pow2z q11EdgeS000G014082F00LogK)) = q11EdgeS000G014082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F00LogY_exact : logCoordinate q11EdgeS000G014082F00LogDown = q11EdgeS000G014082F00LogY := by
  have hBridge1 : q11EdgeS000G014082F00LogDown = N3.frac (1160805492983) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160805492983 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61293865207 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082F00LogDown - (1 : Rat)) = N3.frac (61293865207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160805492983 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260317120759 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082F00LogDown + (1 : Rat)) = N3.frac (2260317120759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61293865207 : Int) * 1099511627776 * (2260317120759 : Int) = (61293865207 : Int) * 1099511627776 * (2260317120759 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082F00LogDown - (1 : Rat)) / (q11EdgeS000G014082F00LogDown + (1 : Rat))) = N3.frac (61293865207) (2260317120759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082F00LogDown = ((q11EdgeS000G014082F00LogDown - (1 : Rat)) / (q11EdgeS000G014082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082F00LogDown = N3.frac (61293865207) (2260317120759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt23 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61293865207 : Int) * 2260317120759 = (61293865207 : Int) * 2260317120759 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082F00LogDown = q11EdgeS000G014082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082F00LogH0 : Rat := ((1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572 : Rat) / 1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385)
def q11EdgeS000G014082F00LogH1 : Rat := ((87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363 : Rat) / 262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585)
def q11EdgeS000G014082F00LogH2 : Rat := ((10273895811328794286392825895676225001386928388030714875755391284900306280032 : Rat) / 51342495904691283083377355439065808147832707599927943158514900164940399484785)
def q11EdgeS000G014082F00LogH3 : Rat := ((287288771703168059958096432348659319174591375658135 : Rat) / 2009871183714107589529883270651116095659491285369197)
def q11EdgeS000G014082F00LogH4 : Rat := ((6248131199062993182496948 : Rat) / 56199368350358813676096891)
def q11EdgeS000G014082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F00LogP1 : Rat := ((3756937912013885152849 : Rat) / 5109033486396255788736081)
def q11EdgeS000G014082F00LogP2 : Rat := ((14114582474727251058304838620045640092816801 : Rat) / 26102223165118280383504977540923585657915471238561)
def q11EdgeS000G014082F00LogP3 : Rat := ((53027610011549574495548975225221388130086250495504315828840216049 : Rat) / 133357132219977358658123001140430670513851188571241410801337403025819219441)
def q11EdgeS000G014082F00LogP4 : Rat := ((199221438435877650760023748773594581250355335490539151580674890077381566210238547873601 : Rat) / 681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721)
def q11EdgeS000G014082F00LogP5 : Rat := ((748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249 : Rat) / 3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401)
def q11EdgeS000G014082F00LogP6 : Rat := ((2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401 : Rat) / 17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481)
theorem q11EdgeS000G014082F00LogH6_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 6 0 = q11EdgeS000G014082F00LogH6 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082F00LogH5_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 5 1 = q11EdgeS000G014082F00LogH5 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3756937912013885152849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109033486396255788736081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH6)) = q11EdgeS000G014082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 5 0 q11EdgeS000G014082F00LogH6 q11EdgeS000G014082F00LogH5 q11EdgeS000G014082F00LogH6_exact hBridge32
theorem q11EdgeS000G014082F00LogH4_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 4 2 = q11EdgeS000G014082F00LogH4 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH4 = N3.frac (6248131199062993182496948) (56199368350358813676096891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56199368350358813676096891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3756937912013885152849 : Int) * (1 : Int) * (56199368350358813676096891 : Int) = (3756937912013885152849 : Int) * 5109033486396255788736081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH5) = N3.frac (3756937912013885152849) (56199368350358813676096891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56199368350358813676096891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56199368350358813676096891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56199368350358813676096891 + (3756937912013885152849 : Int) * 9) * (56199368350358813676096891 : Int) = (6248131199062993182496948 : Int) * 9 * 56199368350358813676096891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH5)) = N3.frac (6248131199062993182496948) (56199368350358813676096891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56199368350358813676096891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56199368350358813676096891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6248131199062993182496948 : Int) * 56199368350358813676096891 = (6248131199062993182496948 : Int) * 56199368350358813676096891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH5)) = q11EdgeS000G014082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 4 1 q11EdgeS000G014082F00LogH5 q11EdgeS000G014082F00LogH4 q11EdgeS000G014082F00LogH5_exact hBridge32
theorem q11EdgeS000G014082F00LogH3_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 3 3 = q11EdgeS000G014082F00LogH3 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH3 = N3.frac (287288771703168059958096432348659319174591375658135) (2009871183714107589529883270651116095659491285369197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F00LogH4 = N3.frac (6248131199062993182496948) (56199368350358813676096891) := rfl
  have hInt19 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56199368350358813676096891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287124454816301084218554752950159442237070183624171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3756937912013885152849 : Int) * (6248131199062993182496948 : Int) * (287124454816301084218554752950159442237070183624171 : Int) = (23473840980996534220239914071410991074456004852 : Int) * 5109033486396255788736081 * 56199368350358813676096891 := rfl
  have hBridge23 : ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH4) = N3.frac (23473840980996534220239914071410991074456004852) (287124454816301084218554752950159442237070183624171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287124454816301084218554752950159442237070183624171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2009871183714107589529883270651116095659491285369197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287124454816301084218554752950159442237070183624171 + (23473840980996534220239914071410991074456004852 : Int) * 7) * (2009871183714107589529883270651116095659491285369197 : Int) = (287288771703168059958096432348659319174591375658135 : Int) * 7 * 287124454816301084218554752950159442237070183624171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH4)) = N3.frac (287288771703168059958096432348659319174591375658135) (2009871183714107589529883270651116095659491285369197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2009871183714107589529883270651116095659491285369197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2009871183714107589529883270651116095659491285369197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287288771703168059958096432348659319174591375658135 : Int) * 2009871183714107589529883270651116095659491285369197 = (287288771703168059958096432348659319174591375658135 : Int) * 2009871183714107589529883270651116095659491285369197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH4)) = q11EdgeS000G014082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 3 2 q11EdgeS000G014082F00LogH4 q11EdgeS000G014082F00LogH3 q11EdgeS000G014082F00LogH4_exact hBridge32
theorem q11EdgeS000G014082F00LogH2_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 2 4 = q11EdgeS000G014082F00LogH2 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH2 = N3.frac (10273895811328794286392825895676225001386928388030714875755391284900306280032) (51342495904691283083377355439065808147832707599927943158514900164940399484785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F00LogH3 = N3.frac (287288771703168059958096432348659319174591375658135) (2009871183714107589529883270651116095659491285369197) := rfl
  have hInt19 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2009871183714107589529883270651116095659491285369197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10268499180938256616675471087813161629566541519985588631702980032988079896957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3756937912013885152849 : Int) * (287288771703168059958096432348659319174591375658135 : Int) * (10268499180938256616675471087813161629566541519985588631702980032988079896957 : Int) = (1079326078107533943470961572612674364077373609025248810482250382445276615 : Int) * 5109033486396255788736081 * 2009871183714107589529883270651116095659491285369197 := rfl
  have hBridge23 : ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH3) = N3.frac (1079326078107533943470961572612674364077373609025248810482250382445276615) (10268499180938256616675471087813161629566541519985588631702980032988079896957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10268499180938256616675471087813161629566541519985588631702980032988079896957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51342495904691283083377355439065808147832707599927943158514900164940399484785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10268499180938256616675471087813161629566541519985588631702980032988079896957 + (1079326078107533943470961572612674364077373609025248810482250382445276615 : Int) * 5) * (51342495904691283083377355439065808147832707599927943158514900164940399484785 : Int) = (10273895811328794286392825895676225001386928388030714875755391284900306280032 : Int) * 5 * 10268499180938256616675471087813161629566541519985588631702980032988079896957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH3)) = N3.frac (10273895811328794286392825895676225001386928388030714875755391284900306280032) (51342495904691283083377355439065808147832707599927943158514900164940399484785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51342495904691283083377355439065808147832707599927943158514900164940399484785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51342495904691283083377355439065808147832707599927943158514900164940399484785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10273895811328794286392825895676225001386928388030714875755391284900306280032 : Int) * 51342495904691283083377355439065808147832707599927943158514900164940399484785 = (10273895811328794286392825895676225001386928388030714875755391284900306280032 : Int) * 51342495904691283083377355439065808147832707599927943158514900164940399484785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH3)) = q11EdgeS000G014082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 2 3 q11EdgeS000G014082F00LogH3 q11EdgeS000G014082F00LogH2 q11EdgeS000G014082F00LogH3_exact hBridge32
theorem q11EdgeS000G014082F00LogH1_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 1 5 = q11EdgeS000G014082F00LogH1 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH1 = N3.frac (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363) (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F00LogH2 = N3.frac (10273895811328794286392825895676225001386928388030714875755391284900306280032) (51342495904691283083377355439065808147832707599927943158514900164940399484785) := rfl
  have hInt19 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51342495904691283083377355439065808147832707599927943158514900164940399484785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3756937912013885152849 : Int) * (10273895811328794286392825895676225001386928388030714875755391284900306280032 : Int) * (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) = (38598388677661800965493194506742808853171313554581212474846222814792955456190552631609158916611168 : Int) * 5109033486396255788736081 * 51342495904691283083377355439065808147832707599927943158514900164940399484785 := rfl
  have hBridge23 : ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH2) = N3.frac (38598388677661800965493194506742808853171313554581212474846222814792955456190552631609158916611168) (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 + (38598388677661800965493194506742808853171313554581212474846222814792955456190552631609158916611168 : Int) * 3) * (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) = (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363 : Int) * 3 * 262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH2)) = N3.frac (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363) (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363 : Int) * 262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 = (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363 : Int) * 262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH2)) = q11EdgeS000G014082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 1 4 q11EdgeS000G014082F00LogH2 q11EdgeS000G014082F00LogH1 q11EdgeS000G014082F00LogH2_exact hBridge32
theorem q11EdgeS000G014082F00LogH0_exact : hsum (q11EdgeS000G014082F00LogY ^ 2) 0 6 = q11EdgeS000G014082F00LogH0 := by
  have hBridge1 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt2 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge6 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge8 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F00LogH0 = N3.frac (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572) (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F00LogH1 = N3.frac (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363) (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585) := rfl
  have hInt19 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3756937912013885152849 : Int) * (87475442006087792126189723832929167611882350118387188530276550914476964677004959455864198618496620363 : Int) * (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) = (328639804442843170922045625754926626823076622475107843624486673333303047819412810173188886290903699752830622268330180864187 : Int) * 5109033486396255788736081 * 262310530852230390975672691915267274409087536414497821953405114074986515164646306709697768378740027585 := rfl
  have hBridge23 : ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH1) = N3.frac (328639804442843170922045625754926626823076622475107843624486673333303047819412810173188886290903699752830622268330180864187) (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 + (328639804442843170922045625754926626823076622475107843624486673333303047819412810173188886290903699752830622268330180864187 : Int) * 1) * (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) = (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572 : Int) * 1 * 1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH1)) = N3.frac (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572) (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572 : Int) * 1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 = (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572 : Int) * 1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F00LogY ^ 2) * q11EdgeS000G014082F00LogH1)) = q11EdgeS000G014082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 0 5 q11EdgeS000G014082F00LogH1 q11EdgeS000G014082F00LogH0 q11EdgeS000G014082F00LogH1_exact hBridge32
theorem q11EdgeS000G014082F00LogP0_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F00LogP0 := by
  have hBridge1 : q11EdgeS000G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082F00LogP1_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F00LogP1 := by
  have hBridge1 : q11EdgeS000G014082F00LogP1 = N3.frac (3756937912013885152849) (5109033486396255788736081) := rfl
  have hBridge2 : q11EdgeS000G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt4 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge8 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge10 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3756937912013885152849 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 1 * 5109033486396255788736081 := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogP0 * (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3756937912013885152849 : Int) * 5109033486396255788736081 = (3756937912013885152849 : Int) * 5109033486396255788736081 := rfl
  have hBridge19 : (q11EdgeS000G014082F00LogP0 * (q11EdgeS000G014082F00LogY ^ 2)) = q11EdgeS000G014082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 0 q11EdgeS000G014082F00LogP0 q11EdgeS000G014082F00LogP1 q11EdgeS000G014082F00LogP0_exact hBridge19
theorem q11EdgeS000G014082F00LogP2_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F00LogP2 := by
  have hBridge1 : q11EdgeS000G014082F00LogP2 = N3.frac (14114582474727251058304838620045640092816801) (26102223165118280383504977540923585657915471238561) := rfl
  have hBridge2 : q11EdgeS000G014082F00LogP1 = N3.frac (3756937912013885152849) (5109033486396255788736081) := rfl
  have hBridge3 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt4 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge8 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge10 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge9.trans hBridge8
  have hInt11 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26102223165118280383504977540923585657915471238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3756937912013885152849 : Int) * (3756937912013885152849 : Int) * (26102223165118280383504977540923585657915471238561 : Int) = (14114582474727251058304838620045640092816801 : Int) * 5109033486396255788736081 * 5109033486396255788736081 := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogP1 * (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (14114582474727251058304838620045640092816801) (26102223165118280383504977540923585657915471238561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26102223165118280383504977540923585657915471238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26102223165118280383504977540923585657915471238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14114582474727251058304838620045640092816801 : Int) * 26102223165118280383504977540923585657915471238561 = (14114582474727251058304838620045640092816801 : Int) * 26102223165118280383504977540923585657915471238561 := rfl
  have hBridge19 : (q11EdgeS000G014082F00LogP1 * (q11EdgeS000G014082F00LogY ^ 2)) = q11EdgeS000G014082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 1 q11EdgeS000G014082F00LogP1 q11EdgeS000G014082F00LogP2 q11EdgeS000G014082F00LogP1_exact hBridge19
theorem q11EdgeS000G014082F00LogP3_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F00LogP3 := by
  have hBridge1 : q11EdgeS000G014082F00LogP3 = N3.frac (53027610011549574495548975225221388130086250495504315828840216049) (133357132219977358658123001140430670513851188571241410801337403025819219441) := rfl
  have hBridge2 : q11EdgeS000G014082F00LogP2 = N3.frac (14114582474727251058304838620045640092816801) (26102223165118280383504977540923585657915471238561) := rfl
  have hBridge3 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt4 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge8 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge10 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge9.trans hBridge8
  have hInt11 : (26102223165118280383504977540923585657915471238561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133357132219977358658123001140430670513851188571241410801337403025819219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14114582474727251058304838620045640092816801 : Int) * (3756937912013885152849 : Int) * (133357132219977358658123001140430670513851188571241410801337403025819219441 : Int) = (53027610011549574495548975225221388130086250495504315828840216049 : Int) * 26102223165118280383504977540923585657915471238561 * 5109033486396255788736081 := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogP2 * (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (53027610011549574495548975225221388130086250495504315828840216049) (133357132219977358658123001140430670513851188571241410801337403025819219441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133357132219977358658123001140430670513851188571241410801337403025819219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133357132219977358658123001140430670513851188571241410801337403025819219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53027610011549574495548975225221388130086250495504315828840216049 : Int) * 133357132219977358658123001140430670513851188571241410801337403025819219441 = (53027610011549574495548975225221388130086250495504315828840216049 : Int) * 133357132219977358658123001140430670513851188571241410801337403025819219441 := rfl
  have hBridge19 : (q11EdgeS000G014082F00LogP2 * (q11EdgeS000G014082F00LogY ^ 2)) = q11EdgeS000G014082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 2 q11EdgeS000G014082F00LogP2 q11EdgeS000G014082F00LogP3 q11EdgeS000G014082F00LogP2_exact hBridge19
theorem q11EdgeS000G014082F00LogP4_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F00LogP4 := by
  have hBridge1 : q11EdgeS000G014082F00LogP4 = N3.frac (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601) (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721) := rfl
  have hBridge2 : q11EdgeS000G014082F00LogP3 = N3.frac (53027610011549574495548975225221388130086250495504315828840216049) (133357132219977358658123001140430670513851188571241410801337403025819219441) := rfl
  have hBridge3 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt4 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge8 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge10 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge9.trans hBridge8
  have hInt11 : (133357132219977358658123001140430670513851188571241410801337403025819219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53027610011549574495548975225221388130086250495504315828840216049 : Int) * (3756937912013885152849 : Int) * (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 : Int) = (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601 : Int) * 133357132219977358658123001140430670513851188571241410801337403025819219441 * 5109033486396255788736081 := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogP3 * (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601) (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601 : Int) * 681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 = (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601 : Int) * 681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 := rfl
  have hBridge19 : (q11EdgeS000G014082F00LogP3 * (q11EdgeS000G014082F00LogY ^ 2)) = q11EdgeS000G014082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 3 q11EdgeS000G014082F00LogP3 q11EdgeS000G014082F00LogP4 q11EdgeS000G014082F00LogP3_exact hBridge19
theorem q11EdgeS000G014082F00LogP5_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F00LogP5 := by
  have hBridge1 : q11EdgeS000G014082F00LogP5 = N3.frac (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249) (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401) := rfl
  have hBridge2 : q11EdgeS000G014082F00LogP4 = N3.frac (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601) (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721) := rfl
  have hBridge3 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt4 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge8 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge10 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge9.trans hBridge8
  have hInt11 : (681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199221438435877650760023748773594581250355335490539151580674890077381566210238547873601 : Int) * (3756937912013885152849 : Int) * (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 : Int) = (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249 : Int) * 681326054161637379157591407572122790672954640037656680398454841753211727700380017427786411373350721 * 5109033486396255788736081 := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogP4 * (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249) (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249 : Int) * 3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 = (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249 : Int) * 3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 := rfl
  have hBridge19 : (q11EdgeS000G014082F00LogP4 * (q11EdgeS000G014082F00LogY ^ 2)) = q11EdgeS000G014082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 4 q11EdgeS000G014082F00LogP4 q11EdgeS000G014082F00LogP5 q11EdgeS000G014082F00LogP4_exact hBridge19
theorem q11EdgeS000G014082F00LogP6_exact : (q11EdgeS000G014082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F00LogP6 := by
  have hBridge1 : q11EdgeS000G014082F00LogP6 = N3.frac (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401) (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481) := rfl
  have hBridge2 : q11EdgeS000G014082F00LogP5 = N3.frac (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249) (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401) := rfl
  have hBridge3 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hInt4 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge8 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge10 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge9.trans hBridge8
  have hInt11 : (3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (748462574945688947257308640454146957587815660431704989262601031591263870588484079554682756767088753817039249 : Int) * (3756937912013885152849 : Int) * (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 : Int) = (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401 : Int) * 3480917625866034419683674434713547660729113454639430688185022731134301909134864537027125716004944742753945107620330520064401 * 5109033486396255788736081 := rfl
  have hBridge15 : (q11EdgeS000G014082F00LogP5 * (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401) (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401 : Int) * 17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 = (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401 : Int) * 17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 := rfl
  have hBridge19 : (q11EdgeS000G014082F00LogP5 * (q11EdgeS000G014082F00LogY ^ 2)) = q11EdgeS000G014082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00LogY ^ 2) 5 q11EdgeS000G014082F00LogP5 q11EdgeS000G014082F00LogP6 q11EdgeS000G014082F00LogP5_exact hBridge19
def q11EdgeS000G014082F00LogPositive : QI := ⟨((586504128527 : Rat) / 274877906944), ((1173008257055 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082F00LogPositive_exact : logPos q11EdgeS000G014082F00LogArgument q11EdgeS000G014082F00LogK = q11EdgeS000G014082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082F00LogArgument q11EdgeS000G014082F00LogK q11EdgeS000G014082F00LogDown q11EdgeS000G014082F00LogUp q11EdgeS000G014082F00LogY q11EdgeS000G014082F00LogH0 q11EdgeS000G014082F00LogP6 q11EdgeS000G014082F00LogPositive
    q11EdgeS000G014082F00LogDown_exact q11EdgeS000G014082F00LogUp_exact q11EdgeS000G014082F00LogY_exact q11EdgeS000G014082F00LogH0_exact q11EdgeS000G014082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00LogDown = N3.frac (1160805492983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082F00LogUp = N3.frac (145100686623) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G014082F00LogY = N3.frac (61293865207) (2260317120759) := rfl
  have hBridge7 : q11EdgeS000G014082F00LogH0 = N3.frac (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572) (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385) := rfl
  have hBridge8 : q11EdgeS000G014082F00LogP6 = N3.frac (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401) (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160805492983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160805492982 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260317120759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260317120758 rfl
  have hInt15 : (0 : Int) * 2260317120759 ≤ (61293865207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61293865207 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G014082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61293865207 : Int) * (1340481925762866094749136702990470776007531756658655922794858238160039538064742259565616589548194629660021697056095580405658572 : Int) * (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) = (82163318470128895057544075552714309550078341109407580841580239562454967139930857697011509611610086660582654136051711223092866892232104404 : Int) * 2260317120759 * 1340153285958423251578214657364715849380708680036180814951233751486706235016922846755443400661903725960268866433827250224794385 := rfl
  have hBridge21 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0) = N3.frac (82163318470128895057544075552714309550078341109407580841580239562454967139930857697011509611610086660582654136051711223092866892232104404) (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (82163318470128895057544075552714309550078341109407580841580239562454967139930857697011509611610086660582654136051711223092866892232104404 : Int) * (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) = (164326636940257790115088151105428619100156682218815161683160479124909934279861715394023019223220173321165308272103422446185733784464208808 : Int) * 1 * 3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) = N3.frac (164326636940257790115088151105428619100156682218815161683160479124909934279861715394023019223220173321165308272103422446185733784464208808) (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40197761568623977000760676775849777217885472224268396834421407242342484952046452336594762153753112709319268757528223789180923907646993858571196791878045650253079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61293865207 : Int) * (2811927423536992664165228259313639232386194939225205901745348844417116042532687365623624183054770139015485182599606610152997170401 : Int) * (40197761568623977000760676775849777217885472224268396834421407242342484952046452336594762153753112709319268757528223789180923907646993858571196791878045650253079 : Int) = (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * 2260317120759 * 17784124713936523359555342192845609422060057959002147824080002121058908469517206863535680402371827933559628728537199941316725129342735538542512352481 := rfl
  have hBridge31 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) = N3.frac (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007) (40197761568623977000760676775849777217885472224268396834421407242342484952046452336594762153753112709319268757528223789180923907646993858571196791878045650253079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260317120759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61293865207 : Int) * (61293865207 : Int) * (5109033486396255788736081 : Int) = (3756937912013885152849 : Int) * 2260317120759 * 2260317120759 := rfl
  have hBridge36 : (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) = N3.frac (3756937912013885152849) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G014082F00LogY ^ 2) = (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogY) := pow_two q11EdgeS000G014082F00LogY
  have hBridge38 : (q11EdgeS000G014082F00LogY ^ 2) = N3.frac (3756937912013885152849) (5109033486396255788736081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109033486396255788736081 - (3756937912013885152849 : Int) * 1) * (5109033486396255788736081 : Int) = (5105276548484241903583232 : Int) * 1 * 5109033486396255788736081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2)) = N3.frac (5105276548484241903583232) (5109033486396255788736081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40197761568623977000760676775849777217885472224268396834421407242342484952046452336594762153753112709319268757528223789180923907646993858571196791878045650253079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109033486396255788736081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40168202064890564783218712625943495403618350226811937816300321376508845158069671930525272299632032973121286319930438352822910009052204675046437153388322554380288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105276548484241903583232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * 5109033486396255788736081 * (40168202064890564783218712625943495403618350226811937816300321376508845158069671930525272299632032973121286319930438352822910009052204675046437153388322554380288 : Int) = (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * 40197761568623977000760676775849777217885472224268396834421407242342484952046452336594762153753112709319268757528223789180923907646993858571196791878045650253079 * (5105276548484241903583232 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))) = N3.frac (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007) (40168202064890564783218712625943495403618350226811937816300321376508845158069671930525272299632032973121286319930438352822910009052204675046437153388322554380288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40168202064890564783218712625943495403618350226811937816300321376508845158069671930525272299632032973121286319930438352822910009052204675046437153388322554380288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * (20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 : Int) = (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * 1 * 40168202064890564783218712625943495403618350226811937816300321376508845158069671930525272299632032973121286319930438352822910009052204675046437153388322554380288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2)))) = N3.frac (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007) (20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G014082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G014082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G014082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G014082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((145100686623 : Int) * 1099511627776 - (1160805492983 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G014082F00LogUp - q11EdgeS000G014082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160805492983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160805492983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160805492983 : Int) = (1 : Int) * 1099511627776 * (1160805492983 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G014082F00LogUp - q11EdgeS000G014082F00LogDown) / q11EdgeS000G014082F00LogDown) = N3.frac (1) (1160805492983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2577459632497144573589867393498040955065510806220432676545937288325984230976137282208704972559722115775282538862203127639470058914183133315479717342417363906068480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((164326636940257790115088151105428619100156682218815161683160479124909934279861715394023019223220173321165308272103422446185733784464208808 : Int) * 20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 - (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * 3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215) * (2577459632497144573589867393498040955065510806220432676545937288325984230976137282208704972559722115775282538862203127639470058914183133315479717342417363906068480 : Int) = (139822154310397069382922389690176671021028976177887630010814230861429194285977044763428513240286192911430030977621658356565363425661976103915781366292534478207011 : Int) * 3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 * 20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) = N3.frac (139822154310397069382922389690176671021028976177887630010814230861429194285977044763428513240286192911430030977621658356565363425661976103915781366292534478207011) (2577459632497144573589867393498040955065510806220432676545937288325984230976137282208704972559722115775282538862203127639470058914183133315479717342417363906068480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G014082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2577459632497144573589867393498040955065510806220432676545937288325984230976137282208704972559722115775282538862203127639470058914183133315479717342417363906068480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (245805705308641869887339343404583068377066689130824344305604676086996481988538482876654145484897815301445249448986351741740232364099801379726382955781685248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((139822154310397069382922389690176671021028976177887630010814230861429194285977044763428513240286192911430030977621658356565363425661976103915781366292534478207011 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2577459632497144573589867393498040955065510806220432676545937288325984230976137282208704972559722115775282538862203127639470058914183133315479717342417363906068480) * (245805705308641869887339343404583068377066689130824344305604676086996481988538482876654145484897815301445249448986351741740232364099801379726382955781685248000000000000000000000 : Int) = (524473074543743393075618910856705800431280620351222291953715501458152281450331230607595495421886516228075230733140622337282421094439153630190917161749854966263317271239300563123 : Int) * 2577459632497144573589867393498040955065510806220432676545937288325984230976137282208704972559722115775282538862203127639470058914183133315479717342417363906068480 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogK : Rat) * L2.lo)) = N3.frac (524473074543743393075618910856705800431280620351222291953715501458152281450331230607595495421886516228075230733140622337282421094439153630190917161749854966263317271239300563123) (245805705308641869887339343404583068377066689130824344305604676086996481988538482876654145484897815301445249448986351741740232364099801379726382955781685248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((164326636940257790115088151105428619100156682218815161683160479124909934279861715394023019223220173321165308272103422446185733784464208808 : Int) * 20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 + (172353900470143227535491320102757445446506381572495327558400298108895925194675818280006346170984574399183800467966069413944006209611304138007 : Int) * 3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215) * (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 : Int) = (419466462931191208281479672432540298265415245012786123026252606395108985077899363834135402120758958809894979484523097357067616637319801760484228880278307620886423 : Int) * 3029171416693256027790748857024266243230376556898339603597286852155213972797904232618309612394501864682169086607217150428901479815990138215 * 20084101032445282391609356312971747701809175113405968908150160688254422579034835965262636149816016486560643159965219176411455004526102337523218576694161277190144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) = N3.frac (419466462931191208281479672432540298265415245012786123026252606395108985077899363834135402120758958809894979484523097357067616637319801760484228880278307620886423) (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160805492983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((419466462931191208281479672432540298265415245012786123026252606395108985077899363834135402120758958809894979484523097357067616637319801760484228880278307620886423 : Int) * 1160805492983 + (1 : Int) * 7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440) * (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 : Int) = (419466462937852426671841540261335758603216769950038602363542053713714783981880128572208609056533994322745832225141815391663553537754973205740257931922183367006103 : Int) * 7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 * 1160805492983 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogUp - q11EdgeS000G014082F00LogDown) / q11EdgeS000G014082F00LogDown)) = N3.frac (419466462937852426671841540261335758603216769950038602363542053713714783981880128572208609056533994322745832225141815391663553537754973205740257931922183367006103) (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G014082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (737417115925925609662018030213749205131200067392473032916814028260989445965615448629962436454693445904335748346959055225220697092299404139179148867345055744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((419466462937852426671841540261335758603216769950038602363542053713714783981880128572208609056533994322745832225141815391663553537754973205740257931922183367006103 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440) * (737417115925925609662018030213749205131200067392473032916814028260989445965615448629962436454693445904335748346959055225220697092299404139179148867345055744000000000000000000000 : Int) = (1573419223631865442531211544036647251939139736263270956149717762765399522345994762787299971927591602357811019733650605735978371196385171103542354486202498032127391108159292325351 : Int) * 7732378897491433720769602180494122865196532418661298029637811864977952692928411846626114917679166347325847616586609382918410176742549399946439152027252091718205440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogUp - q11EdgeS000G014082F00LogDown) / q11EdgeS000G014082F00LogDown)) + ((q11EdgeS000G014082F00LogK : Rat) * L2.hi)) = N3.frac (1573419223631865442531211544036647251939139736263270956149717762765399522345994762787299971927591602357811019733650605735978371196385171103542354486202498032127391108159292325351) (737417115925925609662018030213749205131200067392473032916814028260989445965615448629962436454693445904335748346959055225220697092299404139179148867345055744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (245805705308641869887339343404583068377066689130824344305604676086996481988538482876654145484897815301445249448986351741740232364099801379726382955781685248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346016514108 : Int) * 245805705308641869887339343404583068377066689130824344305604676086996481988538482876654145484897815301445249448986351741740232364099801379726382955781685248000000000000000000000 ≤ (524473074543743393075618910856705800431280620351222291953715501458152281450331230607595495421886516228075230733140622337282421094439153630190917161749854966263317271239300563123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236376796148414637803322532253754745674074456947776218737164100331321851827550155876139302595429288054758847549286297293733353438097101403542188705490058353857870983083168104448 rfl
  have hInt114 : (524473074543743393075618910856705800431280620351222291953715501458152281450331230607595495421886516228075230733140622337282421094439153630190917161749854966263317271239300563123 : Int) * 1099511627776 < ((2346016514108 : Int)+1) * 245805705308641869887339343404583068377066689130824344305604676086996481988538482876654145484897815301445249448986351741740232364099801379726382955781685248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9428909160227232084016811150828322702992232183048125568440575755674630160988327000514842889468527246686401899700054448006878926002699976184194250291626894142129016916831895551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogK : Rat) * L2.lo))) = N3.frac (2346016514108) 1099511627776 := root129_rdn_cert (2346016514108 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (737417115925925609662018030213749205131200067392473032916814028260989445965615448629962436454693445904335748346959055225220697092299404139179148867345055744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346016514110 : Int)-1) * 737417115925925609662018030213749205131200067392473032916814028260989445965615448629962436454693445904335748346959055225220697092299404139179148867345055744000000000000000000000 < (1573419223631865442531211544036647251939139736263270956149717762765399522345994762787299971927591602357811019733650605735978371196385171103542354486202498032127391108159292325351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670192662356837568769775391653145803996922810029235746088760730125219636572547971053004643085998469449893665589699709391371721189259722457701405846657049432411979746902200549375 rfl
  have hInt118 : (1573419223631865442531211544036647251939139736263270956149717762765399522345994762787299971927591602357811019733650605735978371196385171103542354486202498032127391108159292325351 : Int) * 1099511627776 ≤ (2346016514110 : Int) * 737417115925925609662018030213749205131200067392473032916814028260989445965615448629962436454693445904335748346959055225220697092299404139179148867345055744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67224453569088040892242638560603401134277257363237286828053298135769809393067477576957793368694976454442082757259345833848975903039681681477743020688006311588020253097799450624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogUp - q11EdgeS000G014082F00LogDown) / q11EdgeS000G014082F00LogDown)) + ((q11EdgeS000G014082F00LogK : Rat) * L2.hi))) = N3.frac (2346016514110) 1099511627776 := root129_rup_cert (2346016514110 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G014082F00LogPositive.lo = N3.frac (586504128527) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G014082F00LogPositive.hi = N3.frac (1173008257055) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346016514108 : Int) * 274877906944 = (586504128527 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogK : Rat) * L2.lo))) = q11EdgeS000G014082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346016514110 : Int) * 549755813888 = (1173008257055 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082F00LogY * q11EdgeS000G014082F00LogP6) / ((1 : Rat) - (q11EdgeS000G014082F00LogY ^ 2))))) + ((q11EdgeS000G014082F00LogUp - q11EdgeS000G014082F00LogDown) / q11EdgeS000G014082F00LogDown)) + ((q11EdgeS000G014082F00LogK : Rat) * L2.hi))) = q11EdgeS000G014082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G014082F00LogValue : QI := ⟨((586504128527 : Rat) / 274877906944), ((1173008257055 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082F00LogValue_exact : logI q11EdgeS000G014082F00LogArgument = q11EdgeS000G014082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082F00LogArgument q11EdgeS000G014082F00LogK q11EdgeS000G014082F00LogPositive q11EdgeS000G014082F00LogValue q11EdgeS000G014082F00LogK_exact q11EdgeS000G014082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00LogArgument = N3.frac (211201528524701304607178820529950985294814121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (211201528524701304607178820529950985294814121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211201528524701304607178820529950985294814120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F00LogPositive.lo = N3.frac (586504128527) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G014082F00LogPositive.hi = N3.frac (1173008257055) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G014082F00LogValue.lo = N3.frac (586504128527) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G014082F00LogValue.hi = N3.frac (1173008257055) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586504128527 : Int) * 274877906944 = (586504128527 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G014082F00LogPositive.lo = q11EdgeS000G014082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1173008257055 : Int) * 549755813888 = (1173008257055 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G014082F00LogPositive.hi = q11EdgeS000G014082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082F00AtanMagnitude : Rat := ((4844072114102137487663 : Rat) / 42448275850000000000)
def q11EdgeS000G014082F00AtanReduced : Rat := ((42448275850000000000 : Rat) / 4844072114102137487663)
def q11EdgeS000G014082F00AtanRatio : Rat := ((42448275850000000000 : Rat) / 4844072114102137487663)
def q11EdgeS000G014082F00AtanDown : Rat := ((2408736481 : Rat) / 274877906944)
def q11EdgeS000G014082F00AtanUp : Rat := ((9634945925 : Rat) / 1099511627776)
def q11EdgeS000G014082F00AtanIndex : Nat := 0
theorem q11EdgeS000G014082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082F00AtanArgument = q11EdgeS000G014082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082F00AtanArgument = N3.frac (4844072114102137487663) (42448275850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (0 : Int) * 42448275850000000000 ≤ (4844072114102137487663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4844072114102137487663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082F00AtanMagnitude = N3.frac (4844072114102137487663) (42448275850000000000) := rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4844072114102137487663 : Int) * 42448275850000000000 = (4844072114102137487663 : Int) * 42448275850000000000 := rfl
  have hBridge11 : q11EdgeS000G014082F00AtanArgument = q11EdgeS000G014082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082F00AtanMagnitude = q11EdgeS000G014082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G014082F00AtanMagnitude = N3.frac (4844072114102137487663) (42448275850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt5 : (1 : Int) * 42448275850000000000 < (4844072114102137487663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4801623838252137487662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (42448275850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 42448275850000000000 * (4844072114102137487663 : Int) = (42448275850000000000 : Int) * 1 * (4844072114102137487663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082F00AtanMagnitude) = N3.frac (42448275850000000000) (4844072114102137487663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082F00AtanReduced = N3.frac (42448275850000000000) (4844072114102137487663) := rfl
  have hInt14 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (42448275850000000000 : Int) * 4844072114102137487663 = (42448275850000000000 : Int) * 4844072114102137487663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082F00AtanMagnitude) = q11EdgeS000G014082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082F00AtanIndex_exact : atIdx q11EdgeS000G014082F00AtanReduced = q11EdgeS000G014082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G014082F00AtanReduced = N3.frac (42448275850000000000) (4844072114102137487663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4844072114102137487663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4844072114102137487662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (42448275850000000000 : Int) * 8 < (1 : Int) * 4844072114102137487663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4504485907302137487662 rfl
  have hBridge13 : q11EdgeS000G014082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082F00AtanIndex]
theorem q11EdgeS000G014082F00AtanRatio_exact : (q11EdgeS000G014082F00AtanReduced - (q11EdgeS000G014082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082F00AtanReduced * ((q11EdgeS000G014082F00AtanIndex : Rat) / 4)) = q11EdgeS000G014082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G014082F00AtanReduced = N3.frac (42448275850000000000) (4844072114102137487663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42448275850000000000 : Int) * 1 - (0 : Int) * 4844072114102137487663) * (4844072114102137487663 : Int) = (42448275850000000000 : Int) * 4844072114102137487663 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082F00AtanReduced - ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (42448275850000000000) (4844072114102137487663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42448275850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4844072114102137487663 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082F00AtanReduced * ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082F00AtanReduced * ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42448275850000000000 : Int) * 1 * (4844072114102137487663 : Int) = (42448275850000000000 : Int) * 4844072114102137487663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F00AtanReduced - ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F00AtanReduced * ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (42448275850000000000) (4844072114102137487663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082F00AtanRatio = N3.frac (42448275850000000000) (4844072114102137487663) := rfl
  have hInt35 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4844072114102137487663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (42448275850000000000 : Int) * 4844072114102137487663 = (42448275850000000000 : Int) * 4844072114102137487663 := rfl
  have hBridge38 : ((q11EdgeS000G014082F00AtanReduced - ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F00AtanReduced * ((q11EdgeS000G014082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082F00AtanDown_exact : rdn q11EdgeS000G014082F00AtanRatio = q11EdgeS000G014082F00AtanDown := by
  have hBridge1 : q11EdgeS000G014082F00AtanRatio = N3.frac (42448275850000000000) (4844072114102137487663) := rfl
  have hInt2 : 0 < (4844072114102137487663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9634945924 : Int) * 4844072114102137487663 ≤ (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4787717503153777864388 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 < ((9634945924 : Int)+1) * 4844072114102137487663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56354610948359623274 rfl
  have hBridge5 : (rdn q11EdgeS000G014082F00AtanRatio) = N3.frac (9634945924) 1099511627776 := root129_rdn_cert (9634945924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9634945924 : Int) * 274877906944 = (2408736481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082F00AtanRatio) = q11EdgeS000G014082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082F00AtanUp_exact : rup q11EdgeS000G014082F00AtanRatio = q11EdgeS000G014082F00AtanUp := by
  have hBridge1 : q11EdgeS000G014082F00AtanRatio = N3.frac (42448275850000000000) (4844072114102137487663) := rfl
  have hInt2 : 0 < (4844072114102137487663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9634945925 : Int)-1) * 4844072114102137487663 < (42448275850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4787717503153777864387 rfl
  have hInt4 : (42448275850000000000 : Int) * 1099511627776 ≤ (9634945925 : Int) * 4844072114102137487663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56354610948359623275 rfl
  have hBridge5 : (rup q11EdgeS000G014082F00AtanRatio) = N3.frac (9634945925) 1099511627776 := root129_rup_cert (9634945925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F00AtanUp = N3.frac (9634945925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9634945925 : Int) * 1099511627776 = (9634945925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082F00AtanRatio) = q11EdgeS000G014082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082F00AtanH0 : Rat := ((8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G014082F00AtanH1 : Rat := ((37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G014082F00AtanH2 : Rat := ((298915493427845385506086912118232785503731865340208497211652889547139333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G014082F00AtanH3 : Rat := ((565156332587971576328360646367185893456780831935 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G014082F00AtanH4 : Rat := ((831084282882143455240247 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G014082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F00AtanP1 : Rat := ((5802011434900263361 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G014082F00AtanP2 : Rat := ((33663336690713412985077013467159016321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G014082F00AtanP3 : Rat := ((195315064416416812388237178168755071178421453468597314881 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G014082F00AtanP4 : Rat := ((1133220237152331879131839857936552943406044392660580509255404876004344375041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G014082F00AtanP5 : Rat := ((6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G014082F00AtanP6 : Rat := ((38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G014082F00AtanH6_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 6 0 = q11EdgeS000G014082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082F00AtanH5_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 5 1 = q11EdgeS000G014082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5802011434900263361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH6)) = q11EdgeS000G014082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F00AtanDown ^ 2) 5 0 q11EdgeS000G014082F00AtanH6 q11EdgeS000G014082F00AtanH5 q11EdgeS000G014082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e23fdb4eb6138bd6 : q11EdgeS000G014082F00AtanH4 = N3.frac (831084282882143455240247) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanH4_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 4 2 = q11EdgeS000G014082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH4 = N3.frac (831084282882143455240247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e23fdb4eb6138bd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5802011434900263361 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-5802011434900263361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH5) = N3.frac (-5802011434900263361) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-5802011434900263361 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831084282882143455240247 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH5)) = N3.frac (831084282882143455240247) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831084282882143455240247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831084282882143455240247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH5)) = q11EdgeS000G014082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F00AtanDown ^ 2) 4 1 q11EdgeS000G014082F00AtanH5 q11EdgeS000G014082F00AtanH4 q11EdgeS000G014082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e66db57130b5ae4a : q11EdgeS000G014082F00AtanH3 = N3.frac (565156332587971576328360646367185893456780831935) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanH3_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 3 3 = q11EdgeS000G014082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH3 = N3.frac (565156332587971576328360646367185893456780831935) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e66db57130b5ae4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F00AtanH4 = N3.frac (831084282882143455240247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e23fdb4eb6138bd6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5802011434900263361 : Int) * (831084282882143455240247 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-4821960512648081531513933544882935826690167 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH4) = N3.frac (-4821960512648081531513933544882935826690167) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-4821960512648081531513933544882935826690167 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565156332587971576328360646367185893456780831935 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH4)) = N3.frac (565156332587971576328360646367185893456780831935) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565156332587971576328360646367185893456780831935 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565156332587971576328360646367185893456780831935 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH4)) = q11EdgeS000G014082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F00AtanDown ^ 2) 3 2 q11EdgeS000G014082F00AtanH4 q11EdgeS000G014082F00AtanH3 q11EdgeS000G014082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6b38a2bcc366cea0 : q11EdgeS000G014082F00AtanH2 = N3.frac (298915493427845385506086912118232785503731865340208497211652889547139333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanH2_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 2 4 = q11EdgeS000G014082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH2 = N3.frac (298915493427845385506086912118232785503731865340208497211652889547139333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6b38a2bcc366cea0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F00AtanH3 = N3.frac (565156332587971576328360646367185893456780831935) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e66db57130b5ae4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5802011434900263361 : Int) * (565156332587971576328360646367185893456780831935 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-3279043504181707436190233328175881111358403384274091764788179233535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH3) = N3.frac (-3279043504181707436190233328175881111358403384274091764788179233535) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-3279043504181707436190233328175881111358403384274091764788179233535 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298915493427845385506086912118232785503731865340208497211652889547139333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH3)) = N3.frac (298915493427845385506086912118232785503731865340208497211652889547139333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298915493427845385506086912118232785503731865340208497211652889547139333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298915493427845385506086912118232785503731865340208497211652889547139333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH3)) = q11EdgeS000G014082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F00AtanDown ^ 2) 2 3 q11EdgeS000G014082F00AtanH3 q11EdgeS000G014082F00AtanH2 q11EdgeS000G014082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_096fc7c4e1a0b2b3 : q11EdgeS000G014082F00AtanH1 = N3.frac (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanH1_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 1 5 = q11EdgeS000G014082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH1 = N3.frac (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_096fc7c4e1a0b2b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F00AtanH2 = N3.frac (298915493427845385506086912118232785503731865340208497211652889547139333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6b38a2bcc366cea0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5802011434900263361 : Int) * (298915493427845385506086912118232785503731865340208497211652889547139333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-1734311110937213447458779638451790270827993609232019727899942693332163250766202945861878213 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH2) = N3.frac (-1734311110937213447458779638451790270827993609232019727899942693332163250766202945861878213) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-1734311110937213447458779638451790270827993609232019727899942693332163250766202945861878213 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH2)) = N3.frac (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH2)) = q11EdgeS000G014082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F00AtanDown ^ 2) 1 4 q11EdgeS000G014082F00AtanH2 q11EdgeS000G014082F00AtanH1 q11EdgeS000G014082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b24c28d09dcdebf : q11EdgeS000G014082F00AtanH0 = N3.frac (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanH0_exact : hsum (-q11EdgeS000G014082F00AtanDown ^ 2) 0 6 = q11EdgeS000G014082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge8 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (-5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F00AtanH0 = N3.frac (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6b24c28d09dcdebf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F00AtanH1 = N3.frac (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_096fc7c4e1a0b2b3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5802011434900263361 : Int) * (37642690531550365660793417542166856625960307921337269892027975561375634256375696127323321630267 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-218403320904467094405820782822153147282847861358651759145748273862535211109403766609590951787967431937426168747387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH1) = N3.frac (-218403320904467094405820782822153147282847861358651759145748273862535211109403766609590951787967431937426168747387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-218403320904467094405820782822153147282847861358651759145748273862535211109403766609590951787967431937426168747387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH1)) = N3.frac (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F00AtanDown ^ 2)) * q11EdgeS000G014082F00AtanH1)) = q11EdgeS000G014082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F00AtanDown ^ 2) 0 5 q11EdgeS000G014082F00AtanH1 q11EdgeS000G014082F00AtanH0 q11EdgeS000G014082F00AtanH1_exact hBridge33
theorem q11EdgeS000G014082F00AtanP0_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38efca04b56f1a5b : q11EdgeS000G014082F00AtanP1 = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanP1_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP1 = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_38efca04b56f1a5b
  have hBridge2 : q11EdgeS000G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge10 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5802011434900263361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00AtanP0 * (q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5802011434900263361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (5802011434900263361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F00AtanP0 * (q11EdgeS000G014082F00AtanDown ^ 2)) = q11EdgeS000G014082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00AtanDown ^ 2) 0 q11EdgeS000G014082F00AtanP0 q11EdgeS000G014082F00AtanP1 q11EdgeS000G014082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2782ccac7e2340e : q11EdgeS000G014082F00AtanP2 = N3.frac (33663336690713412985077013467159016321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanP2_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP2 = N3.frac (33663336690713412985077013467159016321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2782ccac7e2340e
  have hBridge2 : q11EdgeS000G014082F00AtanP1 = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_38efca04b56f1a5b
  have hBridge3 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge10 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5802011434900263361 : Int) * (5802011434900263361 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33663336690713412985077013467159016321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00AtanP1 * (q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (33663336690713412985077013467159016321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33663336690713412985077013467159016321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33663336690713412985077013467159016321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F00AtanP1 * (q11EdgeS000G014082F00AtanDown ^ 2)) = q11EdgeS000G014082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00AtanDown ^ 2) 1 q11EdgeS000G014082F00AtanP1 q11EdgeS000G014082F00AtanP2 q11EdgeS000G014082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_10c220aaf929e266 : q11EdgeS000G014082F00AtanP3 = N3.frac (195315064416416812388237178168755071178421453468597314881) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanP3_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP3 = N3.frac (195315064416416812388237178168755071178421453468597314881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10c220aaf929e266
  have hBridge2 : q11EdgeS000G014082F00AtanP2 = N3.frac (33663336690713412985077013467159016321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2782ccac7e2340e
  have hBridge3 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge10 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33663336690713412985077013467159016321 : Int) * (5802011434900263361 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (195315064416416812388237178168755071178421453468597314881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00AtanP2 * (q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (195315064416416812388237178168755071178421453468597314881) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195315064416416812388237178168755071178421453468597314881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (195315064416416812388237178168755071178421453468597314881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F00AtanP2 * (q11EdgeS000G014082F00AtanDown ^ 2)) = q11EdgeS000G014082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00AtanDown ^ 2) 2 q11EdgeS000G014082F00AtanP2 q11EdgeS000G014082F00AtanP3 q11EdgeS000G014082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0b3ee0ca22f1e8cc : q11EdgeS000G014082F00AtanP4 = N3.frac (1133220237152331879131839857936552943406044392660580509255404876004344375041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanP4_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP4 = N3.frac (1133220237152331879131839857936552943406044392660580509255404876004344375041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0b3ee0ca22f1e8cc
  have hBridge2 : q11EdgeS000G014082F00AtanP3 = N3.frac (195315064416416812388237178168755071178421453468597314881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10c220aaf929e266
  have hBridge3 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge10 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195315064416416812388237178168755071178421453468597314881 : Int) * (5802011434900263361 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1133220237152331879131839857936552943406044392660580509255404876004344375041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00AtanP3 * (q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (1133220237152331879131839857936552943406044392660580509255404876004344375041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1133220237152331879131839857936552943406044392660580509255404876004344375041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1133220237152331879131839857936552943406044392660580509255404876004344375041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F00AtanP3 * (q11EdgeS000G014082F00AtanDown ^ 2)) = q11EdgeS000G014082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00AtanDown ^ 2) 3 q11EdgeS000G014082F00AtanP3 q11EdgeS000G014082F00AtanP4 q11EdgeS000G014082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6b10e34243ed083 : q11EdgeS000G014082F00AtanP5 = N3.frac (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanP5_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP5 = N3.frac (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e6b10e34243ed083
  have hBridge2 : q11EdgeS000G014082F00AtanP4 = N3.frac (1133220237152331879131839857936552943406044392660580509255404876004344375041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0b3ee0ca22f1e8cc
  have hBridge3 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge10 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1133220237152331879131839857936552943406044392660580509255404876004344375041 : Int) * (5802011434900263361 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00AtanP4 * (q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F00AtanP4 * (q11EdgeS000G014082F00AtanDown ^ 2)) = q11EdgeS000G014082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00AtanDown ^ 2) 4 q11EdgeS000G014082F00AtanP4 q11EdgeS000G014082F00AtanP5 q11EdgeS000G014082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0337f6efdfe28f85 : q11EdgeS000G014082F00AtanP6 = N3.frac (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanP6_exact : (q11EdgeS000G014082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G014082F00AtanP6 = N3.frac (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0337f6efdfe28f85
  have hBridge2 : q11EdgeS000G014082F00AtanP5 = N3.frac (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e6b10e34243ed083
  have hBridge3 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2408736481 : Int) * (2408736481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5802011434900263361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F00AtanDown ^ 2) = (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanDown) := pow_two q11EdgeS000G014082F00AtanDown
  have hBridge10 : (q11EdgeS000G014082F00AtanDown ^ 2) = N3.frac (5802011434900263361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6574956774218217821937616215699491736807948148513442108429219858349920698748925536469855172801 : Int) * (5802011434900263361 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F00AtanP5 * (q11EdgeS000G014082F00AtanDown ^ 2)) = N3.frac (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F00AtanP5 * (q11EdgeS000G014082F00AtanDown ^ 2)) = q11EdgeS000G014082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F00AtanDown ^ 2) 5 q11EdgeS000G014082F00AtanP5 q11EdgeS000G014082F00AtanP6 q11EdgeS000G014082F00AtanP5_exact hBridge19
def q11EdgeS000G014082F00AtanSeries : QI := ⟨((20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Rat) / (45045 * 2 ^ 494)), ((20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G014082F00AtanShifted : QI := ⟨((20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Rat) / (45045 * 2 ^ 494)), ((20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G014082F00AtanPositive : QI := ⟨((68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G014082F00AtanValue : QI := ⟨((1717474126861 : Rat) / 1099511627776), ((1717474126863 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_19dbe949e7a0b188 : q11EdgeS000G014082F00AtanSeries.lo = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad4729e2ebb5a1cf : q11EdgeS000G014082F00AtanSeries.hi = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanSeries_exact : atser q11EdgeS000G014082F00AtanRatio = q11EdgeS000G014082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082F00AtanRatio q11EdgeS000G014082F00AtanDown q11EdgeS000G014082F00AtanUp q11EdgeS000G014082F00AtanH0 q11EdgeS000G014082F00AtanP6 q11EdgeS000G014082F00AtanSeries
    q11EdgeS000G014082F00AtanDown_exact q11EdgeS000G014082F00AtanUp_exact q11EdgeS000G014082F00AtanH0_exact q11EdgeS000G014082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00AtanDown = N3.frac (2408736481) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082F00AtanUp = N3.frac (9634945925) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082F00AtanH0 = N3.frac (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6b24c28d09dcdebf
  have hBridge7 : q11EdgeS000G014082F00AtanP6 = N3.frac (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0337f6efdfe28f85
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2408736481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2408736481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2408736481 : Int) * (8532778563585774937314773800904529211515298187898814642268406542083101585928755269267792444871726576030247947982072453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (20553215010403834264165583834501770309907064034785067565488875431654628523655549084006309820298709169141278391779808251526257893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanH0) = N3.frac (20553215010403834264165583834501770309907064034785067565488875431654628523655549084006309820298709169141278391779808251526257893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2408736481 : Int) * (38147974387989048897972036241999919271621959216724572027497839944059516167420578980151859907516527699683064044161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) = N3.frac (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) / (13 : Rat)) = N3.frac (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((20553215010403834264165583834501770309907064034785067565488875431654628523655549084006309820298709169141278391779808251526257893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanH0) - ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) / (13 : Rat))) = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((20553215010403834264165583834501770309907064034785067565488875431654628523655549084006309820298709169141278391779808251526257893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (91888417584602870309038090613959349948610761206018661971746182221955155827675252259633559879236346380673608501029995737441 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20188441245511625480834162453258857131459713130140177352079676811225889565521441268871859762272348910577367467166196694737489877115314066687679104358889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanH0) + ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) / (13 : Rat))) = N3.frac (20188441245511625480834162453258857131459713130140177352079676811225889565521441268871859762272348910577367467166196694737489877115314066687679104358889) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9634945925 : Int) * 274877906944 - (2408736481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G014082F00AtanUp - q11EdgeS000G014082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((20188441245511625480834162453258857131459713130140177352079676811225889565521441268871859762272348910577367467166196694737489877115314066687679104358889 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanH0) + ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F00AtanUp - q11EdgeS000G014082F00AtanDown)) = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082F00AtanSeries.lo = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19dbe949e7a0b188
  have hBridge52 : q11EdgeS000G014082F00AtanSeries.hi = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad4729e2ebb5a1cf
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanH0) - ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) / (13 : Rat))) = q11EdgeS000G014082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanH0) + ((q11EdgeS000G014082F00AtanDown * q11EdgeS000G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F00AtanUp - q11EdgeS000G014082F00AtanDown)) = q11EdgeS000G014082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b6523f43b9628335 : q11EdgeS000G014082F00AtanShifted.lo = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4bb68512b97b963 : q11EdgeS000G014082F00AtanShifted.hi = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanShifted_exact : atanS q11EdgeS000G014082F00AtanReduced = q11EdgeS000G014082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082F00AtanReduced q11EdgeS000G014082F00AtanRatio q11EdgeS000G014082F00AtanIndex q11EdgeS000G014082F00AtanSeries q11EdgeS000G014082F00AtanShifted
    q11EdgeS000G014082F00AtanIndex_exact q11EdgeS000G014082F00AtanRatio_exact q11EdgeS000G014082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00AtanSeries.lo = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19dbe949e7a0b188
  have hBridge5 : q11EdgeS000G014082F00AtanSeries.hi = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad4729e2ebb5a1cf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082F00AtanSeries.lo) = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082F00AtanSeries.hi) = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082F00AtanShifted.lo = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6523f43b9628335
  have hBridge17 : q11EdgeS000G014082F00AtanShifted.hi = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4bb68512b97b963
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082F00AtanSeries.lo) = q11EdgeS000G014082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082F00AtanSeries.hi) = q11EdgeS000G014082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_291b2722068664d8 : q11EdgeS000G014082F00AtanPositive.lo = N3.frac (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8646b34dcdb95b40 : q11EdgeS000G014082F00AtanPositive.hi = N3.frac (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F00AtanPositive_exact : atanP q11EdgeS000G014082F00AtanMagnitude = q11EdgeS000G014082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082F00AtanMagnitude q11EdgeS000G014082F00AtanReduced q11EdgeS000G014082F00AtanShifted q11EdgeS000G014082F00AtanPositive
    q11EdgeS000G014082F00AtanReduced_exact q11EdgeS000G014082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00AtanMagnitude = N3.frac (4844072114102137487663) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (1 : Int) * 42448275850000000000 < (4844072114102137487663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4801623838252137487662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082F00AtanShifted.lo = N3.frac (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6523f43b9628335
  have hBridge24 : q11EdgeS000G014082F00AtanShifted.hi = N3.frac (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4bb68512b97b963
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (20188441247607014302331481645885691750743883642137602957977932300850192030935322659788212367470958566859062175050007753025762516156342299030779723848169 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F00AtanShifted.hi) = N3.frac (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (20188441245511625480834161816472123270161821888506209397341381667353314407812113804670816964123119024787869307905626731629609459047207154549808643892759 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F00AtanShifted.lo) = N3.frac (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082F00AtanPositive.lo = N3.frac (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_291b2722068664d8
  have hBridge46 : q11EdgeS000G014082F00AtanPositive.hi = N3.frac (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8646b34dcdb95b40
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F00AtanShifted.hi) = q11EdgeS000G014082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F00AtanShifted.lo) = q11EdgeS000G014082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082F00AtanValue_exact : atanI q11EdgeS000G014082F00AtanArgument = q11EdgeS000G014082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082F00AtanArgument q11EdgeS000G014082F00AtanMagnitude q11EdgeS000G014082F00AtanPositive q11EdgeS000G014082F00AtanValue
    q11EdgeS000G014082F00AtanMagnitude_exact q11EdgeS000G014082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00AtanArgument = N3.frac (4844072114102137487663) (42448275850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42448275850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42448275849999999999 rfl
  have hInt7 : (0 : Int) * 42448275850000000000 ≤ (4844072114102137487663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4844072114102137487663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F00AtanPositive.lo = N3.frac (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_291b2722068664d8
  have hBridge10 : q11EdgeS000G014082F00AtanPositive.hi = N3.frac (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8646b34dcdb95b40
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717474126861 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30147902113413536515457584213432749833651393740441062554901318621628271375610241028078914981254220037323180488342764525921416742380595278204602100891384978296052645888 rfl
  have hInt13 : (68641206486451065654868028000985771506204223509497183260192643284640240446289526187139634455883721162851985776655474438640070960987602188269218152004440613220587133563 : Int) * 1099511627776 < ((1717474126861 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13795586464393922879099930541577617742112857302166320410864533017848250491619865958895831397650466162956320796770910889180287652767386225427223204708615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G014082F00AtanPositive.lo) = N3.frac (1717474126861) 1099511627776 := root129_rdn_cert (1717474126861 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717474126863 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30147902354995433151549023660443484383075920907517527285961649872855716570630438384186621943702567578590674641177934891849187876701125857784910015786226466087675887615 rfl
  have hInt17 : (68641206486491032025126680529732458958827761467672247945221056951533439364122872215797477640387486435146310666446886240563483715847411576859027422422933549608375166341 : Int) * 1099511627776 ≤ (1717474126863 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13795586222812026243008491094566883192688330135089855679804201766620805296599668602788124435202118621688826643935740523252516518446855645846915289813773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G014082F00AtanPositive.hi) = N3.frac (1717474126863) 1099511627776 := root129_rup_cert (1717474126863 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082F00AtanValue.lo = N3.frac (1717474126861) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082F00AtanValue.hi = N3.frac (1717474126863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717474126861 : Int) * 1099511627776 = (1717474126861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082F00AtanPositive.lo) = q11EdgeS000G014082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717474126863 : Int) * 1099511627776 = (1717474126863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082F00AtanPositive.hi) = q11EdgeS000G014082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082F00 : EV := ⟨⟨((257324243035 : Rat) / 1099511627776), ((257324243039 : Rat) / 1099511627776)⟩, ⟨((586504128527 : Rat) / 549755813888), ((1173008257055 : Rat) / 1099511627776)⟩, ⟨((1717474126861 : Rat) / 1099511627776), ((1717474126863 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082F00AtU_exact : edge q11EdgeS000G014082F00U q11EdgeS000G014082Y = q11EdgeS000G014082F00 := by
  refine q11Edge082_exact q11EdgeS000G014082F00U q11EdgeS000G014082Y q11EdgeS000G014082F00LogArgument q11EdgeS000G014082F00AtanArgument q11EdgeS000G014082F00LogValue q11EdgeS000G014082F00AtanValue q11EdgeS000G014082F00
    q11EdgeS000G014082F00LogArgument_exact q11EdgeS000G014082F00AtanArgument_exact q11EdgeS000G014082F00LogValue_exact q11EdgeS000G014082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F00U = N3.frac (14532216342306412462989) (5000618474289343805000) := rfl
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
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (14532216342306412462989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532216342306412462989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082F00LogValue.lo = N3.frac (586504128527) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G014082F00LogValue.hi = N3.frac (1173008257055) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586504128527 : Int) * (549755813888 : Int) = (586504128527 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) = N3.frac (586504128527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1173008257055 : Int) * (1099511627776 : Int) = (1173008257055 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) = N3.frac (1173008257055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082F00AtanValue.lo = N3.frac (1717474126861) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082F00AtanValue.hi = N3.frac (1717474126863) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586504128527 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36748314639 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) - (1 : Rat)) = N3.frac (36748314639) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (161712887016253353289601515520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532216342306412462989 : Int) * (36748314639 : Int) * (161712887016253353289601515520000 : Int) = (31413791679358457184542983199763 : Int) * 5000618474289343805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) - (1 : Rat))) = N3.frac (31413791679358457184542983199763) (161712887016253353289601515520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1717474126861 : Int) * (8590997122738459393510080512 : Int) = (341736635166720105969609375 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.lo) = N3.frac (341736635166720105969609375) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (161712887016253353289601515520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31413791679358457184542983199763 : Int) * 8590997122738459393510080512 + (341736635166720105969609375 : Int) * 161712887016253353289601515520000) * (2749119079276307005923225763840000 : Int) = (643390181802444206047505714395971 : Int) * 161712887016253353289601515520000 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.lo)) = N3.frac (643390181802444206047505714395971) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1173008257055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73496629279 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) - (1 : Rat)) = N3.frac (73496629279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532216342306412462989 : Int) * (73496629279 : Int) * (5498238158552614011846451527680000 : Int) = (1068068917112719760616767841254931 : Int) * 5000618474289343805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) - (1 : Rat))) = N3.frac (1068068917112719760616767841254931) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1717474126863 : Int) * (8590997122738459393510080512 : Int) = (341736635167118058555703125 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.hi) = N3.frac (341736635167118058555703125) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1068068917112719760616767841254931 : Int) * 8590997122738459393510080512 + (341736635167118058555703125 : Int) * 5498238158552614011846451527680000) * (5498238158552614011846451527680000 : Int) = (1286780363619675318092417841254931 : Int) * 5498238158552614011846451527680000 * 8590997122738459393510080512 := rfl
  have hBridge77 : ((q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.hi)) = N3.frac (1286780363619675318092417841254931) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749119079276307005923225763840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (257324243035 : Int) * 2749119079276307005923225763840000 ≤ (643390181802444206047505714395971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 850146737251620214638155971690496 rfl
  have hInt80 : (643390181802444206047505714395971 : Int) * 1099511627776 < ((257324243035 : Int)+1) * 2749119079276307005923225763840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1898972342024686791285069792149503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.lo))) = N3.frac (257324243035) 1099511627776 := root129_rdn_cert (257324243035 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498238158552614011846451527680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((257324243039 : Int)-1) * 5498238158552614011846451527680000 < (1286780363619675318092417841254931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463954081824419795138446104723455 rfl
  have hInt84 : (1286780363619675318092417841254931 : Int) * 1099511627776 ≤ (257324243039 : Int) * 5498238158552614011846451527680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4034284076728194216708005422956544 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.hi))) = N3.frac (257324243039) 1099511627776 := root129_rup_cert (257324243039 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082F00.g.lo = N3.frac (257324243035) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (257324243035 : Int) * 1099511627776 = (257324243035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.lo))) = q11EdgeS000G014082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082F00.g.hi = N3.frac (257324243039) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257324243039 : Int) * 1099511627776 = (257324243039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F00AtanValue.hi))) = q11EdgeS000G014082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082F00.l.lo = N3.frac (586504128527) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586504128527 : Int) * 549755813888 = (586504128527 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.lo) = q11EdgeS000G014082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082F00.l.hi = N3.frac (1173008257055) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1173008257055 : Int) * 1099511627776 = (1173008257055 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F00LogValue.hi) = q11EdgeS000G014082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082F00.a.lo = N3.frac (1717474126861) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717474126861 : Int) * 1099511627776 = (1717474126861 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082F00AtanValue.lo = q11EdgeS000G014082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082F00.a.hi = N3.frac (1717474126863) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717474126863 : Int) * 1099511627776 = (1717474126863 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082F00AtanValue.hi = q11EdgeS000G014082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082F00_exact : edge (q11EdgeS000G014082X + frequencyEdge 0) q11EdgeS000G014082Y = q11EdgeS000G014082F00 := by
  rw [q11EdgeS000G014082F00U_exact]
  exact q11EdgeS000G014082F00AtU_exact

end Li2Lean.P0.Q11Data
end
