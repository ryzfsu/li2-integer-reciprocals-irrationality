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
def q11EdgeS000G014082F04U : Rat := ((34534690239463787682989 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082F04LogArgument : Rat := ((1192661046640819144297594888303634305159974121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082F04AtanArgument : Rat := ((34534690239463787682989 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082F04U_exact : q11EdgeS000G014082X + frequencyEdge 4 = q11EdgeS000G014082F04U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 2 + (9 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (34534690239463787682989 : Int) * 5000618474289343805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G014082X + frequencyEdge 4) = N3.frac (34534690239463787682989) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082F04U = N3.frac (34534690239463787682989) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34534690239463787682989 : Int) * 5000618474289343805000 = (34534690239463787682989 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X + frequencyEdge 4) = q11EdgeS000G014082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082F04LogArgument_exact : q11EdgeS000G014082F04U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082F04LogArgument := by
  have hBridge1 : q11EdgeS000G014082F04U = N3.frac (34534690239463787682989) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34534690239463787682989 : Int) * (34534690239463787682989 : Int) * (25006185125403884629324626977491878025000000 : Int) = (1192644829935715405058592388303634305159974121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082F04U * q11EdgeS000G014082F04U) = N3.frac (1192644829935715405058592388303634305159974121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04U ^ 2) = (q11EdgeS000G014082F04U * q11EdgeS000G014082F04U) := pow_two q11EdgeS000G014082F04U
  have hBridge8 : (q11EdgeS000G014082F04U ^ 2) = N3.frac (1192644829935715405058592388303634305159974121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192644829935715405058592388303634305159974121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (1192661046640819144297594888303634305159974121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082F04U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (1192661046640819144297594888303634305159974121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082F04LogArgument = N3.frac (1192661046640819144297594888303634305159974121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192661046640819144297594888303634305159974121 : Int) * 25006185125403884629324626977491878025000000 = (1192661046640819144297594888303634305159974121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082F04U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082F04AtanArgument_exact : q11EdgeS000G014082F04U / q11EdgeS000G014082Y = q11EdgeS000G014082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G014082F04U = N3.frac (34534690239463787682989) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34534690239463787682989 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (34534690239463787682989 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082F04U / q11EdgeS000G014082Y) = N3.frac (34534690239463787682989) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082F04AtanArgument = N3.frac (34534690239463787682989) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34534690239463787682989 : Int) * 127344827550000000000 = (34534690239463787682989 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082F04U / q11EdgeS000G014082Y) = q11EdgeS000G014082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082F04LogK : Int := 6
def q11EdgeS000G014082F04LogDown : Rat := ((25605865933 : Rat) / 34359738368)
def q11EdgeS000G014082F04LogUp : Rat := ((819387709857 : Rat) / 1099511627776)
def q11EdgeS000G014082F04LogY : Rat := ((-8753872435 : Rat) / 59965604301)
theorem q11EdgeS000G014082F04LogK_exact : logRed q11EdgeS000G014082F04LogArgument = q11EdgeS000G014082F04LogK := by
  have hBridge1 : q11EdgeS000G014082F04LogArgument = N3.frac (1192661046640819144297594888303634305159974121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10345798066539578918270711805043733462432281 : Int) * 1192661046640819144297594888303634305159974121 + (-493439134697854668270924134512692885908712387 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082F04LogArgument.num = (1192661046640819144297594888303634305159974121 : Int) ∧ q11EdgeS000G014082F04LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (10345798066539578918270711805043733462432281) (-493439134697854668270924134512692885908712387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192661046640819144297594888303634305159974121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192661046640819144297594888303634305159974121 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192661046640819144297594888303634305159974121 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1192661046640819144297594888303634305159974121 : Int) * 1 * (800197924012924308138388063279740096800000000 : Int) = (1192661046640819144297594888303634305159974121 : Int) * 25006185125403884629324626977491878025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192661046640819144297594888303634305159974121) (800197924012924308138388063279740096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800197924012924308138388063279740096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800197924012924308138388063279740096799999999 rfl
  have hInt41 : (4 : Int) * 800197924012924308138388063279740096800000000 < (1192661046640819144297594888303634305159974121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377191443870760200339232411791942528279922362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G014082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192661046640819144297594888303634305159974121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G014082F04LogDown_exact : rdn (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK) = q11EdgeS000G014082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogArgument = N3.frac (1192661046640819144297594888303634305159974121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600395848025848616276776126559480193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192661046640819144297594888303634305159974121 : Int) * 1 * (1600395848025848616276776126559480193600000000 : Int) = (1192661046640819144297594888303634305159974121 : Int) * 25006185125403884629324626977491878025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK) = N3.frac (1192661046640819144297594888303634305159974121) (1600395848025848616276776126559480193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600395848025848616276776126559480193600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819387709856 : Int) * 1600395848025848616276776126559480193600000000 ≤ (1192661046640819144297594888303634305159974121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123797770697868020158965803382353741144784896 rfl
  have hInt18 : (1192661046640819144297594888303634305159974121 : Int) * 1099511627776 < ((819387709856 : Int)+1) * 1600395848025848616276776126559480193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476598077327980596117810323177126452455215103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK)) = N3.frac (819387709856) 1099511627776 := root129_rdn_cert (819387709856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F04LogDown = N3.frac (25605865933) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819387709856 : Int) * 34359738368 = (25605865933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK)) = q11EdgeS000G014082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F04LogUp_exact : rup (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK) = q11EdgeS000G014082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogArgument = N3.frac (1192661046640819144297594888303634305159974121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600395848025848616276776126559480193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192661046640819144297594888303634305159974121 : Int) * 1 * (1600395848025848616276776126559480193600000000 : Int) = (1192661046640819144297594888303634305159974121 : Int) * 25006185125403884629324626977491878025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK) = N3.frac (1192661046640819144297594888303634305159974121) (1600395848025848616276776126559480193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600395848025848616276776126559480193600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819387709857 : Int)-1) * 1600395848025848616276776126559480193600000000 < (1192661046640819144297594888303634305159974121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123797770697868020158965803382353741144784895 rfl
  have hInt18 : (1192661046640819144297594888303634305159974121 : Int) * 1099511627776 ≤ (819387709857 : Int) * 1600395848025848616276776126559480193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1476598077327980596117810323177126452455215104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK)) = N3.frac (819387709857) 1099511627776 := root129_rup_cert (819387709857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F04LogUp = N3.frac (819387709857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819387709857 : Int) * 1099511627776 = (819387709857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082F04LogArgument / pow2z q11EdgeS000G014082F04LogK)) = q11EdgeS000G014082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F04LogY_exact : logCoordinate q11EdgeS000G014082F04LogDown = q11EdgeS000G014082F04LogY := by
  have hBridge1 : q11EdgeS000G014082F04LogDown = N3.frac (25605865933) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25605865933 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8753872435 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082F04LogDown - (1 : Rat)) = N3.frac (-8753872435) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25605865933 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59965604301 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082F04LogDown + (1 : Rat)) = N3.frac (59965604301) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8753872435 : Int) * 34359738368 * (59965604301 : Int) = (-8753872435 : Int) * 34359738368 * (59965604301 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082F04LogDown - (1 : Rat)) / (q11EdgeS000G014082F04LogDown + (1 : Rat))) = N3.frac (-8753872435) (59965604301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082F04LogDown = ((q11EdgeS000G014082F04LogDown - (1 : Rat)) / (q11EdgeS000G014082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082F04LogDown = N3.frac (-8753872435) (59965604301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt23 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8753872435 : Int) * 59965604301 = (-8753872435 : Int) * 59965604301 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082F04LogDown = q11EdgeS000G014082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082F04LogH0 : Rat := ((67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564 : Rat) / 66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889)
def q11EdgeS000G014082F04LogH1 : Rat := ((6272730953519597432602133174835608281076371619605296182969292502246898822590259852243 : Rat) / 18576984021641283423980706321380364726309663453674337991366900133282510910334234950489)
def q11EdgeS000G014082F04LogH2 : Rat := ((5246160105977291449196832930455954879642360145708120293553770464 : Rat) / 25830974021496266206383127234691499773401087593058466852283875445)
def q11EdgeS000G014082F04LogH3 : Rat := ((1460929263716387382408454579074658796961389 : Rat) / 10056905958154232369806601844357628603277823)
def q11EdgeS000G014082F04LogH4 : Rat := ((45167545717732303196 : Rat) / 399541522131567744289)
def q11EdgeS000G014082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F04LogP1 : Rat := ((76630282608252829225 : Rat) / 3595873699184109698601)
def q11EdgeS000G014082F04LogP2 : Rat := ((5872200212620696031590687160217014100625 : Rat) / 12930307660484013046894202371316951061357201)
def q11EdgeS000G014082F04LogP3 : Rat := ((449988361825366289039260178664974414092749817936875090765625 : Rat) / 46495753238693279171489629022444699592121957667505240334110975801)
def q11EdgeS000G014082F04LogP4 : Rat := ((34482735337102547680974047242536483648561863488103184724353366069870077625390625 : Rat) / 167192856194771550815826356892423282536786971083069041922302101199542598193008114554401)
def q11EdgeS000G014082F04LogP5 : Rat := ((2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625 : Rat) / 601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001)
def q11EdgeS000G014082F04LogP6 : Rat := ((202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625 : Rat) / 2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601)
theorem q11EdgeS000G014082F04LogH6_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 6 0 = q11EdgeS000G014082F04LogH6 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082F04LogH5_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 5 1 = q11EdgeS000G014082F04LogH5 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76630282608252829225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3595873699184109698601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH6)) = q11EdgeS000G014082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 5 0 q11EdgeS000G014082F04LogH6 q11EdgeS000G014082F04LogH5 q11EdgeS000G014082F04LogH6_exact hBridge32
theorem q11EdgeS000G014082F04LogH4_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 4 2 = q11EdgeS000G014082F04LogH4 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH4 = N3.frac (45167545717732303196) (399541522131567744289) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76630282608252829225 : Int) * (1 : Int) * (3595873699184109698601 : Int) = (6966389328022984475 : Int) * 3595873699184109698601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH5) = N3.frac (6966389328022984475) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399541522131567744289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3595873699184109698601 + (6966389328022984475 : Int) * 9) * (399541522131567744289 : Int) = (45167545717732303196 : Int) * 9 * 3595873699184109698601 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH5)) = N3.frac (45167545717732303196) (399541522131567744289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399541522131567744289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399541522131567744289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45167545717732303196 : Int) * 399541522131567744289 = (45167545717732303196 : Int) * 399541522131567744289 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH5)) = q11EdgeS000G014082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 4 1 q11EdgeS000G014082F04LogH5 q11EdgeS000G014082F04LogH4 q11EdgeS000G014082F04LogH5_exact hBridge32
theorem q11EdgeS000G014082F04LogH3_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 3 3 = q11EdgeS000G014082F04LogH3 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH3 = N3.frac (1460929263716387382408454579074658796961389) (10056905958154232369806601844357628603277823) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F04LogH4 = N3.frac (45167545717732303196) (399541522131567744289) := rfl
  have hInt19 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399541522131567744289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1436700851164890338543800263479661229039689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76630282608252829225 : Int) * (45167545717732303196 : Int) * (1436700851164890338543800263479661229039689 : Int) = (3461201793071006266379187942142509703100 : Int) * 3595873699184109698601 * 399541522131567744289 := rfl
  have hBridge23 : ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH4) = N3.frac (3461201793071006266379187942142509703100) (1436700851164890338543800263479661229039689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1436700851164890338543800263479661229039689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10056905958154232369806601844357628603277823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1436700851164890338543800263479661229039689 + (3461201793071006266379187942142509703100 : Int) * 7) * (10056905958154232369806601844357628603277823 : Int) = (1460929263716387382408454579074658796961389 : Int) * 7 * 1436700851164890338543800263479661229039689 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH4)) = N3.frac (1460929263716387382408454579074658796961389) (10056905958154232369806601844357628603277823) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10056905958154232369806601844357628603277823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10056905958154232369806601844357628603277823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1460929263716387382408454579074658796961389 : Int) * 10056905958154232369806601844357628603277823 = (1460929263716387382408454579074658796961389 : Int) * 10056905958154232369806601844357628603277823 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH4)) = q11EdgeS000G014082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 3 2 q11EdgeS000G014082F04LogH4 q11EdgeS000G014082F04LogH3 q11EdgeS000G014082F04LogH4_exact hBridge32
theorem q11EdgeS000G014082F04LogH2_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 2 4 = q11EdgeS000G014082F04LogH2 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH2 = N3.frac (5246160105977291449196832930455954879642360145708120293553770464) (25830974021496266206383127234691499773401087593058466852283875445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F04LogH3 = N3.frac (1460929263716387382408454579074658796961389) (10056905958154232369806601844357628603277823) := rfl
  have hInt19 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10056905958154232369806601844357628603277823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5166194804299253241276625446938299954680217518611693370456775089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76630282608252829225 : Int) * (1460929263716387382408454579074658796961389 : Int) * (5166194804299253241276625446938299954680217518611693370456775089 : Int) = (15993060335607641584041496703530984992428525419285384619399075 : Int) * 3595873699184109698601 * 10056905958154232369806601844357628603277823 := rfl
  have hBridge23 : ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH3) = N3.frac (15993060335607641584041496703530984992428525419285384619399075) (5166194804299253241276625446938299954680217518611693370456775089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5166194804299253241276625446938299954680217518611693370456775089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25830974021496266206383127234691499773401087593058466852283875445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5166194804299253241276625446938299954680217518611693370456775089 + (15993060335607641584041496703530984992428525419285384619399075 : Int) * 5) * (25830974021496266206383127234691499773401087593058466852283875445 : Int) = (5246160105977291449196832930455954879642360145708120293553770464 : Int) * 5 * 5166194804299253241276625446938299954680217518611693370456775089 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH3)) = N3.frac (5246160105977291449196832930455954879642360145708120293553770464) (25830974021496266206383127234691499773401087593058466852283875445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25830974021496266206383127234691499773401087593058466852283875445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25830974021496266206383127234691499773401087593058466852283875445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5246160105977291449196832930455954879642360145708120293553770464 : Int) * 25830974021496266206383127234691499773401087593058466852283875445 = (5246160105977291449196832930455954879642360145708120293553770464 : Int) * 25830974021496266206383127234691499773401087593058466852283875445 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH3)) = q11EdgeS000G014082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 2 3 q11EdgeS000G014082F04LogH3 q11EdgeS000G014082F04LogH2 q11EdgeS000G014082F04LogH3_exact hBridge32
theorem q11EdgeS000G014082F04LogH1_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 1 5 = q11EdgeS000G014082F04LogH1 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH1 = N3.frac (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243) (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F04LogH2 = N3.frac (5246160105977291449196832930455954879642360145708120293553770464) (25830974021496266206383127234691499773401087593058466852283875445) := rfl
  have hInt19 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25830974021496266206383127234691499773401087593058466852283875445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76630282608252829225 : Int) * (5246160105977291449196832930455954879642360145708120293553770464 : Int) * (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) = (80402946305836291275231067708820038973150468380516852513659124486061852478848202080 : Int) * 3595873699184109698601 * 25830974021496266206383127234691499773401087593058466852283875445 := rfl
  have hBridge23 : ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH2) = N3.frac (80402946305836291275231067708820038973150468380516852513659124486061852478848202080) (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 + (80402946305836291275231067708820038973150468380516852513659124486061852478848202080 : Int) * 3) * (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) = (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243 : Int) * 3 * 18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH2)) = N3.frac (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243) (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243 : Int) * 18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 = (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243 : Int) * 18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH2)) = q11EdgeS000G014082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 1 4 q11EdgeS000G014082F04LogH2 q11EdgeS000G014082F04LogH1 q11EdgeS000G014082F04LogH2_exact hBridge32
theorem q11EdgeS000G014082F04LogH0_exact : hsum (q11EdgeS000G014082F04LogY ^ 2) 0 6 = q11EdgeS000G014082F04LogH0 := by
  have hBridge1 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt2 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge6 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge8 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F04LogH0 = N3.frac (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564) (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F04LogH1 = N3.frac (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243) (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489) := rfl
  have hInt19 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76630282608252829225 : Int) * (6272730953519597432602133174835608281076371619605296182969292502246898822590259852243 : Int) * (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) = (480681145693741993232304568852501723584407931985692641116877362872830916188815461253506320580735212201675 : Int) * 3595873699184109698601 * 18576984021641283423980706321380364726309663453674337991366900133282510910334234950489 := rfl
  have hBridge23 : ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH1) = N3.frac (480681145693741993232304568852501723584407931985692641116877362872830916188815461253506320580735212201675) (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 + (480681145693741993232304568852501723584407931985692641116877362872830916188815461253506320580735212201675 : Int) * 1) * (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) = (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564 : Int) * 1 * 66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH1)) = N3.frac (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564) (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564 : Int) * 66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 = (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564 : Int) * 66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F04LogY ^ 2) * q11EdgeS000G014082F04LogH1)) = q11EdgeS000G014082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 0 5 q11EdgeS000G014082F04LogH1 q11EdgeS000G014082F04LogH0 q11EdgeS000G014082F04LogH1_exact hBridge32
theorem q11EdgeS000G014082F04LogP0_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F04LogP0 := by
  have hBridge1 : q11EdgeS000G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082F04LogP1_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F04LogP1 := by
  have hBridge1 : q11EdgeS000G014082F04LogP1 = N3.frac (76630282608252829225) (3595873699184109698601) := rfl
  have hBridge2 : q11EdgeS000G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt4 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge8 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge10 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76630282608252829225 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 1 * 3595873699184109698601 := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogP0 * (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76630282608252829225 : Int) * 3595873699184109698601 = (76630282608252829225 : Int) * 3595873699184109698601 := rfl
  have hBridge19 : (q11EdgeS000G014082F04LogP0 * (q11EdgeS000G014082F04LogY ^ 2)) = q11EdgeS000G014082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 0 q11EdgeS000G014082F04LogP0 q11EdgeS000G014082F04LogP1 q11EdgeS000G014082F04LogP0_exact hBridge19
theorem q11EdgeS000G014082F04LogP2_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F04LogP2 := by
  have hBridge1 : q11EdgeS000G014082F04LogP2 = N3.frac (5872200212620696031590687160217014100625) (12930307660484013046894202371316951061357201) := rfl
  have hBridge2 : q11EdgeS000G014082F04LogP1 = N3.frac (76630282608252829225) (3595873699184109698601) := rfl
  have hBridge3 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt4 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge8 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge10 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge9.trans hBridge8
  have hInt11 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12930307660484013046894202371316951061357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76630282608252829225 : Int) * (76630282608252829225 : Int) * (12930307660484013046894202371316951061357201 : Int) = (5872200212620696031590687160217014100625 : Int) * 3595873699184109698601 * 3595873699184109698601 := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogP1 * (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (5872200212620696031590687160217014100625) (12930307660484013046894202371316951061357201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12930307660484013046894202371316951061357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12930307660484013046894202371316951061357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5872200212620696031590687160217014100625 : Int) * 12930307660484013046894202371316951061357201 = (5872200212620696031590687160217014100625 : Int) * 12930307660484013046894202371316951061357201 := rfl
  have hBridge19 : (q11EdgeS000G014082F04LogP1 * (q11EdgeS000G014082F04LogY ^ 2)) = q11EdgeS000G014082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 1 q11EdgeS000G014082F04LogP1 q11EdgeS000G014082F04LogP2 q11EdgeS000G014082F04LogP1_exact hBridge19
theorem q11EdgeS000G014082F04LogP3_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F04LogP3 := by
  have hBridge1 : q11EdgeS000G014082F04LogP3 = N3.frac (449988361825366289039260178664974414092749817936875090765625) (46495753238693279171489629022444699592121957667505240334110975801) := rfl
  have hBridge2 : q11EdgeS000G014082F04LogP2 = N3.frac (5872200212620696031590687160217014100625) (12930307660484013046894202371316951061357201) := rfl
  have hBridge3 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt4 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge8 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge10 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge9.trans hBridge8
  have hInt11 : (12930307660484013046894202371316951061357201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46495753238693279171489629022444699592121957667505240334110975801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5872200212620696031590687160217014100625 : Int) * (76630282608252829225 : Int) * (46495753238693279171489629022444699592121957667505240334110975801 : Int) = (449988361825366289039260178664974414092749817936875090765625 : Int) * 12930307660484013046894202371316951061357201 * 3595873699184109698601 := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogP2 * (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (449988361825366289039260178664974414092749817936875090765625) (46495753238693279171489629022444699592121957667505240334110975801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46495753238693279171489629022444699592121957667505240334110975801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46495753238693279171489629022444699592121957667505240334110975801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (449988361825366289039260178664974414092749817936875090765625 : Int) * 46495753238693279171489629022444699592121957667505240334110975801 = (449988361825366289039260178664974414092749817936875090765625 : Int) * 46495753238693279171489629022444699592121957667505240334110975801 := rfl
  have hBridge19 : (q11EdgeS000G014082F04LogP2 * (q11EdgeS000G014082F04LogY ^ 2)) = q11EdgeS000G014082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 2 q11EdgeS000G014082F04LogP2 q11EdgeS000G014082F04LogP3 q11EdgeS000G014082F04LogP2_exact hBridge19
theorem q11EdgeS000G014082F04LogP4_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F04LogP4 := by
  have hBridge1 : q11EdgeS000G014082F04LogP4 = N3.frac (34482735337102547680974047242536483648561863488103184724353366069870077625390625) (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401) := rfl
  have hBridge2 : q11EdgeS000G014082F04LogP3 = N3.frac (449988361825366289039260178664974414092749817936875090765625) (46495753238693279171489629022444699592121957667505240334110975801) := rfl
  have hBridge3 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt4 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge8 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge10 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge9.trans hBridge8
  have hInt11 : (46495753238693279171489629022444699592121957667505240334110975801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (449988361825366289039260178664974414092749817936875090765625 : Int) * (76630282608252829225 : Int) * (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 : Int) = (34482735337102547680974047242536483648561863488103184724353366069870077625390625 : Int) * 46495753238693279171489629022444699592121957667505240334110975801 * 3595873699184109698601 := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogP3 * (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (34482735337102547680974047242536483648561863488103184724353366069870077625390625) (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34482735337102547680974047242536483648561863488103184724353366069870077625390625 : Int) * 167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 = (34482735337102547680974047242536483648561863488103184724353366069870077625390625 : Int) * 167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 := rfl
  have hBridge19 : (q11EdgeS000G014082F04LogP3 * (q11EdgeS000G014082F04LogY ^ 2)) = q11EdgeS000G014082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 3 q11EdgeS000G014082F04LogP3 q11EdgeS000G014082F04LogP4 q11EdgeS000G014082F04LogP3_exact hBridge19
theorem q11EdgeS000G014082F04LogP5_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F04LogP5 := by
  have hBridge1 : q11EdgeS000G014082F04LogP5 = N3.frac (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625) (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001) := rfl
  have hBridge2 : q11EdgeS000G014082F04LogP4 = N3.frac (34482735337102547680974047242536483648561863488103184724353366069870077625390625) (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401) := rfl
  have hBridge3 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt4 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge8 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge10 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge9.trans hBridge8
  have hInt11 : (167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34482735337102547680974047242536483648561863488103184724353366069870077625390625 : Int) * (76630282608252829225 : Int) * (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 : Int) = (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625 : Int) * 167192856194771550815826356892423282536786971083069041922302101199542598193008114554401 * 3595873699184109698601 := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogP4 * (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625) (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625 : Int) * 601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 = (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625 : Int) * 601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 := rfl
  have hBridge19 : (q11EdgeS000G014082F04LogP4 * (q11EdgeS000G014082F04LogY ^ 2)) = q11EdgeS000G014082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 4 q11EdgeS000G014082F04LogP4 q11EdgeS000G014082F04LogP5 q11EdgeS000G014082F04LogP4_exact hBridge19
theorem q11EdgeS000G014082F04LogP6_exact : (q11EdgeS000G014082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F04LogP6 := by
  have hBridge1 : q11EdgeS000G014082F04LogP6 = N3.frac (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625) (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601) := rfl
  have hBridge2 : q11EdgeS000G014082F04LogP5 = N3.frac (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625) (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001) := rfl
  have hBridge3 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hInt4 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge8 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge10 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge9.trans hBridge8
  have hInt11 : (601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2642421753987754619920996015784820076349310438059554759602279946904112422446167697720467352041015625 : Int) * (76630282608252829225 : Int) * (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 : Int) = (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625 : Int) * 601204394282250067254331715673203400277494178811844427990582071078260453184279593132124831795457049528093001 * 3595873699184109698601 := rfl
  have hBridge15 : (q11EdgeS000G014082F04LogP5 * (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625) (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625 : Int) * 2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 = (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625 : Int) * 2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 := rfl
  have hBridge19 : (q11EdgeS000G014082F04LogP5 * (q11EdgeS000G014082F04LogY ^ 2)) = q11EdgeS000G014082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04LogY ^ 2) 5 q11EdgeS000G014082F04LogP5 q11EdgeS000G014082F04LogP6 q11EdgeS000G014082F04LogP5_exact hBridge19
def q11EdgeS000G014082F04LogPositive : QI := ⟨((2124706750019 : Rat) / 549755813888), ((2124706750051 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082F04LogPositive_exact : logPos q11EdgeS000G014082F04LogArgument q11EdgeS000G014082F04LogK = q11EdgeS000G014082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082F04LogArgument q11EdgeS000G014082F04LogK q11EdgeS000G014082F04LogDown q11EdgeS000G014082F04LogUp q11EdgeS000G014082F04LogY q11EdgeS000G014082F04LogH0 q11EdgeS000G014082F04LogP6 q11EdgeS000G014082F04LogPositive
    q11EdgeS000G014082F04LogDown_exact q11EdgeS000G014082F04LogUp_exact q11EdgeS000G014082F04LogY_exact q11EdgeS000G014082F04LogH0_exact q11EdgeS000G014082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04LogDown = N3.frac (25605865933) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G014082F04LogUp = N3.frac (819387709857) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082F04LogY = N3.frac (-8753872435) (59965604301) := rfl
  have hBridge7 : q11EdgeS000G014082F04LogH0 = N3.frac (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564) (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889) := rfl
  have hBridge8 : q11EdgeS000G014082F04LogP6 = N3.frac (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625) (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25605865933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25605865932 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59965604301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59965604300 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8753872435 : Int) * 1 < (0 : Int) * 59965604301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8753872434 rfl
  have hBridge16 : q11EdgeS000G014082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082F04LogY) = N3.frac (8753872435) (59965604301) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8753872435) (59965604301))
  have hInt18 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8753872435 : Int) * (67281169399277082799269161865875101754417094466635073528959329704901770158886548031489598742298185159767564 : Int) * (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) = (-588970774198897164043734954203237220400811942744267797369355250539816290176582523105160310419414751620615349506698340 : Int) * 59965604301 * 66800488253583340806036857297022600030832686534649380887842452342028939242697732570236092421717449947565889 := rfl
  have hBridge22 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0) = N3.frac (-588970774198897164043734954203237220400811942744267797369355250539816290176582523105160310419414751620615349506698340) (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-588970774198897164043734954203237220400811942744267797369355250539816290176582523105160310419414751620615349506698340 : Int) * (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) = (-1177941548397794328087469908406474440801623885488535594738710501079632580353165046210320620838829503241230699013396680 : Int) * 1 * 4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) = N3.frac (-1177941548397794328087469908406474440801623885488535594738710501079632580353165046210320620838829503241230699013396680) (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129636945637764415420043909567154203570503719646041111123400688812161888754246299404730723628765512507690628202015621179496149700157977075901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8753872435 : Int) * (202489525778276768940087415982477586350978759621095797350313221746108675356662121235960067755975152978348082148681640625 : Int) * (129636945637764415420043909567154203570503719646041111123400688812161888754246299404730723628765512507690628202015621179496149700157977075901 : Int) = (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * 59965604301 * 2161855069233456559209734387817125177919479325052372261315614167017512647449944680325364101240953364434779402991538630696407591601 := rfl
  have hBridge32 : ((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) = N3.frac (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875) (129636945637764415420043909567154203570503719646041111123400688812161888754246299404730723628765512507690628202015621179496149700157977075901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (59965604301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8753872435 : Int) * (-8753872435 : Int) * (3595873699184109698601 : Int) = (76630282608252829225 : Int) * 59965604301 * 59965604301 := rfl
  have hBridge37 : (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) = N3.frac (76630282608252829225) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082F04LogY ^ 2) = (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogY) := pow_two q11EdgeS000G014082F04LogY
  have hBridge39 : (q11EdgeS000G014082F04LogY ^ 2) = N3.frac (76630282608252829225) (3595873699184109698601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3595873699184109698601 - (76630282608252829225 : Int) * 1) * (3595873699184109698601 : Int) = (3519243416575856869376 : Int) * 1 * 3595873699184109698601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2)) = N3.frac (3519243416575856869376) (3595873699184109698601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (129636945637764415420043909567154203570503719646041111123400688812161888754246299404730723628765512507690628202015621179496149700157977075901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3595873699184109698601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (126874302505179806094759994465781758579360068478728617306202892974262150703384201253232244723969196872650011793556785764507085117791903154176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3519243416575856869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * 3595873699184109698601 * (126874302505179806094759994465781758579360068478728617306202892974262150703384201253232244723969196872650011793556785764507085117791903154176 : Int) = (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * 129636945637764415420043909567154203570503719646041111123400688812161888754246299404730723628765512507690628202015621179496149700157977075901 * (3519243416575856869376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))) = N3.frac (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875) (126874302505179806094759994465781758579360068478728617306202892974262150703384201253232244723969196872650011793556785764507085117791903154176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (126874302505179806094759994465781758579360068478728617306202892974262150703384201253232244723969196872650011793556785764507085117791903154176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) = (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * 1 * 126874302505179806094759994465781758579360068478728617306202892974262150703384201253232244723969196872650011793556785764507085117791903154176 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2)))) = N3.frac (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875) (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G014082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G014082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819387709857 : Int) * 34359738368 - (25605865933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G014082F04LogUp - q11EdgeS000G014082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819387709856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25605865933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (819387709856 : Int) = (1 : Int) * 1099511627776 * (25605865933 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082F04LogUp - q11EdgeS000G014082F04LogDown) / q11EdgeS000G014082F04LogDown) = N3.frac (1) (819387709856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1177941548397794328087469908406474440801623885488535594738710501079632580353165046210320620838829503241230699013396680 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 - (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * 4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589) * (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) = (-18654583678668056944941777729226641732558684044837791125308971323227155662359675684178856765145148261915489077367193855311199093587507994435 : Int) * 4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) = N3.frac (-18654583678668056944941777729226641732558684044837791125308971323227155662359675684178856765145148261915489077367193855311199093587507994435) (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18654583678668056944941777729226641732558684044837791125308971323227155662359675684178856765145148261915489077367193855311199093587507994435 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) * (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 : Int) = (116907649766090826386277306270571421719598842738446047673463934086089511480121096210550014715496930468313326084777684024696851692326293238796152201407974113 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogK : Rat) * L2.lo)) = N3.frac (116907649766090826386277306270571421719598842738446047673463934086089511480121096210550014715496930468313326084777684024696851692326293238796152201407974113) (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1177941548397794328087469908406474440801623885488535594738710501079632580353165046210320620838829503241230699013396680 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 + (1772567478086678929425495397259388986163165199117601544919252950459303301719048336696098967889763198202069428156459785457763671875 : Int) * 4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589) * (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) = (-18654583675122921988768419870375650938039906072511460727073768233388649761441069080740760091752950326135962680963054998998279522671980650685 : Int) * 4005731645727977160100432576694861658903103280273555700094992558771558082118382835056697208309173422382509297899288589 * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) = N3.frac (-18654583675122921988768419870375650938039906072511460727073768233388649761441069080740760091752950326135962680963054998998279522671980650685) (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819387709856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18654583675122921988768419870375650938039906072511460727073768233388649761441069080740760091752950326135962680963054998998279522671980650685 : Int) * 819387709856 + (1 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) * (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) = (-18654583675045501799901127230308752525074297580828411615876184636893709064341276681201276876706557080466381884086391275732259375710586216637 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 * 819387709856 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogUp - q11EdgeS000G014082F04LogDown) / q11EdgeS000G014082F04LogDown)) = N3.frac (-18654583675045501799901127230308752525074297580828411615876184636893709064341276681201276876706557080466381884086391275732259375710586216637) (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18654583675045501799901127230308752525074297580828411615876184636893709064341276681201276876706557080466381884086391275732259375710586216637 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088) * (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 : Int) = (116907649767818195287254094508349812902388009402286687162242461771145068945644342824005008125869065528246418167494010819415064656030207945546793669147735327 : Int) * 63437151252589903047379997232890879289680034239364308653101446487131075351692100626616122361984598436325005896778392882253542558895951577088 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogUp - q11EdgeS000G014082F04LogDown) / q11EdgeS000G014082F04LogDown)) + ((q11EdgeS000G014082F04LogK : Rat) * L2.hi)) = N3.frac (116907649767818195287254094508349812902388009402286687162242461771145068945644342824005008125869065528246418167494010819415064656030207945546793669147735327) (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249413500038 : Int) * 30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 ≤ (116907649766090826386277306270571421719598842738446047673463934086089511480121096210550014715496930468313326084777684024696851692326293238796152201407974113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16889218593582293304855812508552850833502388568219276146409494151023385517254094076025859059471370618338588070562390128374913878958109615527416051099762688 rfl
  have hInt115 : (116907649766090826386277306270571421719598842738446047673463934086089511480121096210550014715496930468313326084777684024696851692326293238796152201407974113 : Int) * 1099511627776 < ((4249413500038 : Int)+1) * 30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13359972334204487551934728774525762109040657543538149473241082672750511344629117358632249824379012394587993262969176912189405044465634384472583948900237311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogK : Rat) * L2.lo))) = N3.frac (4249413500038) 1099511627776 := root129_rdn_cert (4249413500038 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249413500102 : Int)-1) * 30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 < (116907649767818195287254094508349812902388009402286687162242461771145068945644342824005008125869065528246418167494010819415064656030207945546793669147735327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10452382225643691039221139021602829831267407695164923060540212165841766746791041646184781036450634320290473770260601528739287026125733542238060013789642751 rfl
  have hInt119 : (116907649767818195287254094508349812902388009402286687162242461771145068945644342824005008125869065528246418167494010819415064656030207945546793669147735327 : Int) * 1099511627776 ≤ (4249413500102 : Int) * 30249190927786780856790541283078612942543046111757425619650576823773896861883211434658108883850383012926581333531567040564318923423744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19796808702143089817569402261475783111275638416592502559110364657932130115092169788473327847399748692636107563270965511825031897298010457761939986210357248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogUp - q11EdgeS000G014082F04LogDown) / q11EdgeS000G014082F04LogDown)) + ((q11EdgeS000G014082F04LogK : Rat) * L2.hi))) = N3.frac (4249413500102) 1099511627776 := root129_rup_cert (4249413500102 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082F04LogPositive.lo = N3.frac (2124706750019) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G014082F04LogPositive.hi = N3.frac (2124706750051) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249413500038 : Int) * 549755813888 = (2124706750019 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogK : Rat) * L2.lo))) = q11EdgeS000G014082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249413500102 : Int) * 549755813888 = (2124706750051 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082F04LogY * q11EdgeS000G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F04LogY) * q11EdgeS000G014082F04LogP6) / ((1 : Rat) - (q11EdgeS000G014082F04LogY ^ 2))))) + ((q11EdgeS000G014082F04LogUp - q11EdgeS000G014082F04LogDown) / q11EdgeS000G014082F04LogDown)) + ((q11EdgeS000G014082F04LogK : Rat) * L2.hi))) = q11EdgeS000G014082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082F04LogValue : QI := ⟨((2124706750019 : Rat) / 549755813888), ((2124706750051 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082F04LogValue_exact : logI q11EdgeS000G014082F04LogArgument = q11EdgeS000G014082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082F04LogArgument q11EdgeS000G014082F04LogK q11EdgeS000G014082F04LogPositive q11EdgeS000G014082F04LogValue q11EdgeS000G014082F04LogK_exact q11EdgeS000G014082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04LogArgument = N3.frac (1192661046640819144297594888303634305159974121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (1192661046640819144297594888303634305159974121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192661046640819144297594888303634305159974120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F04LogPositive.lo = N3.frac (2124706750019) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G014082F04LogPositive.hi = N3.frac (2124706750051) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G014082F04LogValue.lo = N3.frac (2124706750019) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G014082F04LogValue.hi = N3.frac (2124706750051) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124706750019 : Int) * 549755813888 = (2124706750019 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G014082F04LogPositive.lo = q11EdgeS000G014082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124706750051 : Int) * 549755813888 = (2124706750051 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G014082F04LogPositive.hi = q11EdgeS000G014082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082F04AtanMagnitude : Rat := ((34534690239463787682989 : Rat) / 127344827550000000000)
def q11EdgeS000G014082F04AtanReduced : Rat := ((127344827550000000000 : Rat) / 34534690239463787682989)
def q11EdgeS000G014082F04AtanRatio : Rat := ((127344827550000000000 : Rat) / 34534690239463787682989)
def q11EdgeS000G014082F04AtanDown : Rat := ((4054390459 : Rat) / 1099511627776)
def q11EdgeS000G014082F04AtanUp : Rat := ((1013597615 : Rat) / 274877906944)
def q11EdgeS000G014082F04AtanIndex : Nat := 0
theorem q11EdgeS000G014082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082F04AtanArgument = q11EdgeS000G014082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082F04AtanArgument = N3.frac (34534690239463787682989) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (34534690239463787682989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34534690239463787682989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082F04AtanMagnitude = N3.frac (34534690239463787682989) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34534690239463787682989 : Int) * 127344827550000000000 = (34534690239463787682989 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082F04AtanArgument = q11EdgeS000G014082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082F04AtanMagnitude = q11EdgeS000G014082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G014082F04AtanMagnitude = N3.frac (34534690239463787682989) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (34534690239463787682989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34407345411913787682988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (34534690239463787682989 : Int) = (127344827550000000000 : Int) * 1 * (34534690239463787682989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082F04AtanMagnitude) = N3.frac (127344827550000000000) (34534690239463787682989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082F04AtanReduced = N3.frac (127344827550000000000) (34534690239463787682989) := rfl
  have hInt14 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 34534690239463787682989 = (127344827550000000000 : Int) * 34534690239463787682989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082F04AtanMagnitude) = q11EdgeS000G014082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082F04AtanIndex_exact : atIdx q11EdgeS000G014082F04AtanReduced = q11EdgeS000G014082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G014082F04AtanReduced = N3.frac (127344827550000000000) (34534690239463787682989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34534690239463787682989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34534690239463787682988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 34534690239463787682989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33515931619063787682988 rfl
  have hBridge13 : q11EdgeS000G014082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082F04AtanIndex]
theorem q11EdgeS000G014082F04AtanRatio_exact : (q11EdgeS000G014082F04AtanReduced - (q11EdgeS000G014082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082F04AtanReduced * ((q11EdgeS000G014082F04AtanIndex : Rat) / 4)) = q11EdgeS000G014082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G014082F04AtanReduced = N3.frac (127344827550000000000) (34534690239463787682989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 34534690239463787682989) * (34534690239463787682989 : Int) = (127344827550000000000 : Int) * 34534690239463787682989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082F04AtanReduced - ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (34534690239463787682989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34534690239463787682989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082F04AtanReduced * ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082F04AtanReduced * ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (34534690239463787682989 : Int) = (127344827550000000000 : Int) * 34534690239463787682989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F04AtanReduced - ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F04AtanReduced * ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (34534690239463787682989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082F04AtanRatio = N3.frac (127344827550000000000) (34534690239463787682989) := rfl
  have hInt35 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34534690239463787682989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 34534690239463787682989 = (127344827550000000000 : Int) * 34534690239463787682989 := rfl
  have hBridge38 : ((q11EdgeS000G014082F04AtanReduced - ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F04AtanReduced * ((q11EdgeS000G014082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082F04AtanDown_exact : rdn q11EdgeS000G014082F04AtanRatio = q11EdgeS000G014082F04AtanDown := by
  have hBridge1 : q11EdgeS000G014082F04AtanRatio = N3.frac (127344827550000000000) (34534690239463787682989) := rfl
  have hInt2 : 0 < (34534690239463787682989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4054390459 : Int) * 34534690239463787682989 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16952103970887681798049 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((4054390459 : Int)+1) * 34534690239463787682989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17582586268576105884939 rfl
  have hBridge5 : (rdn q11EdgeS000G014082F04AtanRatio) = N3.frac (4054390459) 1099511627776 := root129_rdn_cert (4054390459 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4054390459 : Int) * 1099511627776 = (4054390459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082F04AtanRatio) = q11EdgeS000G014082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082F04AtanUp_exact : rup q11EdgeS000G014082F04AtanRatio = q11EdgeS000G014082F04AtanUp := by
  have hBridge1 : q11EdgeS000G014082F04AtanRatio = N3.frac (127344827550000000000) (34534690239463787682989) := rfl
  have hInt2 : 0 < (34534690239463787682989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4054390460 : Int)-1) * 34534690239463787682989 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16952103970887681798048 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (4054390460 : Int) * 34534690239463787682989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17582586268576105884940 rfl
  have hBridge5 : (rup q11EdgeS000G014082F04AtanRatio) = N3.frac (4054390460) 1099511627776 := root129_rup_cert (4054390460 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F04AtanUp = N3.frac (1013597615) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4054390460 : Int) * 274877906944 = (1013597615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082F04AtanRatio) = q11EdgeS000G014082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082F04AtanH0 : Rat := ((1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G014082F04AtanH1 : Rat := ((352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G014082F04AtanH2 : Rat := ((174916160570961298555592087059871714120586614308588334658174323875199403499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G014082F04AtanH3 : Rat := ((144687131936308093438102831367108180642392961640655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G014082F04AtanH4 : Rat := ((13298036073022974649691807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G014082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F04AtanP1 : Rat := ((16438081994030230681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G014082F04AtanP2 : Rat := ((270210539642460884862025829722073723761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G014082F04AtanP3 : Rat := ((4441743006293928117926543054982571734768312388835500911241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G014082F04AtanP4 : Rat := ((73013735733869925382725868739944732121636283227357371617776508284076935985121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G014082F04AtanP5 : Rat := ((1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G014082F04AtanP6 : Rat := ((19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G014082F04AtanH6_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 6 0 = q11EdgeS000G014082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082F04AtanH5_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 5 1 = q11EdgeS000G014082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16438081994030230681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH6)) = q11EdgeS000G014082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F04AtanDown ^ 2) 5 0 q11EdgeS000G014082F04AtanH6 q11EdgeS000G014082F04AtanH5 q11EdgeS000G014082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8bd73ecc260092a : q11EdgeS000G014082F04AtanH4 = N3.frac (13298036073022974649691807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanH4_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 4 2 = q11EdgeS000G014082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH4 = N3.frac (13298036073022974649691807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8bd73ecc260092a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16438081994030230681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16438081994030230681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH5) = N3.frac (-16438081994030230681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16438081994030230681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298036073022974649691807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH5)) = N3.frac (13298036073022974649691807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298036073022974649691807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298036073022974649691807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH5)) = q11EdgeS000G014082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F04AtanDown ^ 2) 4 1 q11EdgeS000G014082F04AtanH5 q11EdgeS000G014082F04AtanH4 q11EdgeS000G014082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28078d79a7b1c2b3 : q11EdgeS000G014082F04AtanH3 = N3.frac (144687131936308093438102831367108180642392961640655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanH3_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 3 3 = q11EdgeS000G014082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH3 = N3.frac (144687131936308093438102831367108180642392961640655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28078d79a7b1c2b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F04AtanH4 = N3.frac (13298036073022974649691807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8bd73ecc260092a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16438081994030230681 : Int) * (13298036073022974649691807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-218594207327923437423867400548329077765730567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH4) = N3.frac (-218594207327923437423867400548329077765730567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-218594207327923437423867400548329077765730567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687131936308093438102831367108180642392961640655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH4)) = N3.frac (144687131936308093438102831367108180642392961640655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687131936308093438102831367108180642392961640655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687131936308093438102831367108180642392961640655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH4)) = q11EdgeS000G014082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F04AtanDown ^ 2) 3 2 q11EdgeS000G014082F04AtanH4 q11EdgeS000G014082F04AtanH3 q11EdgeS000G014082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b68f2c585080b086 : q11EdgeS000G014082F04AtanH2 = N3.frac (174916160570961298555592087059871714120586614308588334658174323875199403499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanH2_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 2 4 = q11EdgeS000G014082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH2 = N3.frac (174916160570961298555592087059871714120586614308588334658174323875199403499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b68f2c585080b086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F04AtanH3 = N3.frac (144687131936308093438102831367108180642392961640655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28078d79a7b1c2b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16438081994030230681 : Int) * (144687131936308093438102831367108180642392961640655 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-339768419750014630873102735443789266858296419588439172938010553990865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH3) = N3.frac (-339768419750014630873102735443789266858296419588439172938010553990865) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-339768419750014630873102735443789266858296419588439172938010553990865 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174916160570961298555592087059871714120586614308588334658174323875199403499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH3)) = N3.frac (174916160570961298555592087059871714120586614308588334658174323875199403499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174916160570961298555592087059871714120586614308588334658174323875199403499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174916160570961298555592087059871714120586614308588334658174323875199403499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH3)) = q11EdgeS000G014082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F04AtanDown ^ 2) 2 3 q11EdgeS000G014082F04AtanH3 q11EdgeS000G014082F04AtanH2 q11EdgeS000G014082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc0d1640e64bf33a : q11EdgeS000G014082F04AtanH1 = N3.frac (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanH1_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 1 5 = q11EdgeS000G014082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH1 = N3.frac (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc0d1640e64bf33a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F04AtanH2 = N3.frac (174916160570961298555592087059871714120586614308588334658174323875199403499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b68f2c585080b086
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16438081994030230681 : Int) * (174916160570961298555592087059871714120586614308588334658174323875199403499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2875286189546419515709502003187737488985561579073931312973014467711412129843914333984568552819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH2) = N3.frac (-2875286189546419515709502003187737488985561579073931312973014467711412129843914333984568552819) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2875286189546419515709502003187737488985561579073931312973014467711412129843914333984568552819 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH2)) = N3.frac (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH2)) = q11EdgeS000G014082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F04AtanDown ^ 2) 1 4 q11EdgeS000G014082F04AtanH2 q11EdgeS000G014082F04AtanH1 q11EdgeS000G014082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7d7bf2fafc764df : q11EdgeS000G014082F04AtanH0 = N3.frac (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanH0_exact : hsum (-q11EdgeS000G014082F04AtanDown ^ 2) 0 6 = q11EdgeS000G014082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge8 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (-16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F04AtanH0 = N3.frac (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7d7bf2fafc764df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F04AtanH1 = N3.frac (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc0d1640e64bf33a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16438081994030230681 : Int) * (352434985640760617175662872015972911171957260627268633109948892276198543341675846839454759775982221 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5793355191527690003283736406315291376774970787636950439417299926334477852962535449772769971982377235740948023984722501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH1) = N3.frac (-5793355191527690003283736406315291376774970787636950439417299926334477852962535449772769971982377235740948023984722501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5793355191527690003283736406315291376774970787636950439417299926334477852962535449772769971982377235740948023984722501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH1)) = N3.frac (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F04AtanDown ^ 2)) * q11EdgeS000G014082F04AtanH1)) = q11EdgeS000G014082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F04AtanDown ^ 2) 0 5 q11EdgeS000G014082F04AtanH1 q11EdgeS000G014082F04AtanH0 q11EdgeS000G014082F04AtanH1_exact hBridge33
theorem q11EdgeS000G014082F04AtanP0_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ee8101e1949ecb2 : q11EdgeS000G014082F04AtanP1 = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanP1_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP1 = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ee8101e1949ecb2
  have hBridge2 : q11EdgeS000G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge10 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16438081994030230681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04AtanP0 * (q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16438081994030230681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16438081994030230681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F04AtanP0 * (q11EdgeS000G014082F04AtanDown ^ 2)) = q11EdgeS000G014082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04AtanDown ^ 2) 0 q11EdgeS000G014082F04AtanP0 q11EdgeS000G014082F04AtanP1 q11EdgeS000G014082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab49a925109ba8e1 : q11EdgeS000G014082F04AtanP2 = N3.frac (270210539642460884862025829722073723761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanP2_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP2 = N3.frac (270210539642460884862025829722073723761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab49a925109ba8e1
  have hBridge2 : q11EdgeS000G014082F04AtanP1 = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ee8101e1949ecb2
  have hBridge3 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge10 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16438081994030230681 : Int) * (16438081994030230681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (270210539642460884862025829722073723761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04AtanP1 * (q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (270210539642460884862025829722073723761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270210539642460884862025829722073723761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (270210539642460884862025829722073723761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F04AtanP1 * (q11EdgeS000G014082F04AtanDown ^ 2)) = q11EdgeS000G014082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04AtanDown ^ 2) 1 q11EdgeS000G014082F04AtanP1 q11EdgeS000G014082F04AtanP2 q11EdgeS000G014082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b3c3069ffea5a3b1 : q11EdgeS000G014082F04AtanP3 = N3.frac (4441743006293928117926543054982571734768312388835500911241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanP3_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP3 = N3.frac (4441743006293928117926543054982571734768312388835500911241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3c3069ffea5a3b1
  have hBridge2 : q11EdgeS000G014082F04AtanP2 = N3.frac (270210539642460884862025829722073723761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab49a925109ba8e1
  have hBridge3 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge10 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270210539642460884862025829722073723761 : Int) * (16438081994030230681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4441743006293928117926543054982571734768312388835500911241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04AtanP2 * (q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (4441743006293928117926543054982571734768312388835500911241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4441743006293928117926543054982571734768312388835500911241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4441743006293928117926543054982571734768312388835500911241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F04AtanP2 * (q11EdgeS000G014082F04AtanDown ^ 2)) = q11EdgeS000G014082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04AtanDown ^ 2) 2 q11EdgeS000G014082F04AtanP2 q11EdgeS000G014082F04AtanP3 q11EdgeS000G014082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cab3d094ca656f8e : q11EdgeS000G014082F04AtanP4 = N3.frac (73013735733869925382725868739944732121636283227357371617776508284076935985121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanP4_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP4 = N3.frac (73013735733869925382725868739944732121636283227357371617776508284076935985121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cab3d094ca656f8e
  have hBridge2 : q11EdgeS000G014082F04AtanP3 = N3.frac (4441743006293928117926543054982571734768312388835500911241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3c3069ffea5a3b1
  have hBridge3 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge10 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4441743006293928117926543054982571734768312388835500911241 : Int) * (16438081994030230681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (73013735733869925382725868739944732121636283227357371617776508284076935985121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04AtanP3 * (q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (73013735733869925382725868739944732121636283227357371617776508284076935985121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73013735733869925382725868739944732121636283227357371617776508284076935985121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (73013735733869925382725868739944732121636283227357371617776508284076935985121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F04AtanP3 * (q11EdgeS000G014082F04AtanDown ^ 2)) = q11EdgeS000G014082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04AtanDown ^ 2) 3 q11EdgeS000G014082F04AtanP3 q11EdgeS000G014082F04AtanP4 q11EdgeS000G014082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1508e6bf826fb27b : q11EdgeS000G014082F04AtanP5 = N3.frac (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanP5_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP5 = N3.frac (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1508e6bf826fb27b
  have hBridge2 : q11EdgeS000G014082F04AtanP4 = N3.frac (73013735733869925382725868739944732121636283227357371617776508284076935985121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cab3d094ca656f8e
  have hBridge3 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge10 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73013735733869925382725868739944732121636283227357371617776508284076935985121 : Int) * (16438081994030230681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04AtanP4 * (q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F04AtanP4 * (q11EdgeS000G014082F04AtanDown ^ 2)) = q11EdgeS000G014082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04AtanDown ^ 2) 4 q11EdgeS000G014082F04AtanP4 q11EdgeS000G014082F04AtanP5 q11EdgeS000G014082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ebc4c0c354079c13 : q11EdgeS000G014082F04AtanP6 = N3.frac (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanP6_exact : (q11EdgeS000G014082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G014082F04AtanP6 = N3.frac (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ebc4c0c354079c13
  have hBridge2 : q11EdgeS000G014082F04AtanP5 = N3.frac (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1508e6bf826fb27b
  have hBridge3 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4054390459 : Int) * (4054390459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16438081994030230681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F04AtanDown ^ 2) = (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanDown) := pow_two q11EdgeS000G014082F04AtanDown
  have hBridge10 : (q11EdgeS000G014082F04AtanDown ^ 2) = N3.frac (16438081994030230681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1200205774683808851325498584181831958292147946291107058269610562315052373878937949242497613697401 : Int) * (16438081994030230681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F04AtanP5 * (q11EdgeS000G014082F04AtanDown ^ 2)) = N3.frac (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F04AtanP5 * (q11EdgeS000G014082F04AtanDown ^ 2)) = q11EdgeS000G014082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F04AtanDown ^ 2) 5 q11EdgeS000G014082F04AtanP5 q11EdgeS000G014082F04AtanP6 q11EdgeS000G014082F04AtanP5_exact hBridge19
def q11EdgeS000G014082F04AtanSeries : QI := ⟨((81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Rat) / (6435 * 2 ^ 520)), ((81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G014082F04AtanShifted : QI := ⟨((81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Rat) / (6435 * 2 ^ 520)), ((81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G014082F04AtanPositive : QI := ⟨((660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151 : Rat) / (122737884521484375 * 2 ^ 520)), ((660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G014082F04AtanValue : QI := ⟨((861527227047 : Rat) / 549755813888), ((107690903381 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_6a0894b45bf587d7 : q11EdgeS000G014082F04AtanSeries.lo = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a47e5b5ab9424bfb : q11EdgeS000G014082F04AtanSeries.hi = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanSeries_exact : atser q11EdgeS000G014082F04AtanRatio = q11EdgeS000G014082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082F04AtanRatio q11EdgeS000G014082F04AtanDown q11EdgeS000G014082F04AtanUp q11EdgeS000G014082F04AtanH0 q11EdgeS000G014082F04AtanP6 q11EdgeS000G014082F04AtanSeries
    q11EdgeS000G014082F04AtanDown_exact q11EdgeS000G014082F04AtanUp_exact q11EdgeS000G014082F04AtanH0_exact q11EdgeS000G014082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04AtanDown = N3.frac (4054390459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082F04AtanUp = N3.frac (1013597615) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G014082F04AtanH0 = N3.frac (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7d7bf2fafc764df
  have hBridge7 : q11EdgeS000G014082F04AtanP6 = N3.frac (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ebc4c0c354079c13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4054390459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4054390459 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (4054390459 : Int) * (1278207896297828224189676706405084562501827592479678001900736964187694238420483428806224677103696244183536329178486024498619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (5182353899368376174575538244743319039295598961012546642298531812671212205461279243919563090659581806051863937901137045792041132276121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanH0) = N3.frac (5182353899368376174575538244743319039295598961012546642298531812671212205461279243919563090659581806051863937901137045792041132276121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4054390459 : Int) * (19729080933961022360220325410961262710400268755438661246237125772398674391129902809099412869069559279700541360160081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) = N3.frac (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) / (13 : Rat)) = N3.frac (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((5182353899368376174575538244743319039295598961012546642298531812671212205461279243919563090659581806051863937901137045792041132276121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanH0) - ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) / (13 : Rat))) = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((5182353899368376174575538244743319039295598961012546642298531812671212205461279243919563090659581806051863937901137045792041132276121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (79989397503490378135162948484076597551639329713086312516476852383196190995644712178809957918857437350952787267767915119067179 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (81446058659250787446788189671470475849005321921253864666881614197189769472325223006318491489408011431259232566109755374849399131484546540186618692127526556453 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanH0) + ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) / (13 : Rat))) = N3.frac (81446058659250787446788189671470475849005321921253864666881614197189769472325223006318491489408011431259232566109755374849399131484546540186618692127526556453) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1013597615 : Int) * 1099511627776 - (4054390459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G014082F04AtanUp - q11EdgeS000G014082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((81446058659250787446788189671470475849005321921253864666881614197189769472325223006318491489408011431259232566109755374849399131484546540186618692127526556453 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanH0) + ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F04AtanUp - q11EdgeS000G014082F04AtanDown)) = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082F04AtanSeries.lo = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a0894b45bf587d7
  have hBridge52 : q11EdgeS000G014082F04AtanSeries.hi = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a47e5b5ab9424bfb
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanH0) - ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) / (13 : Rat))) = q11EdgeS000G014082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanH0) + ((q11EdgeS000G014082F04AtanDown * q11EdgeS000G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F04AtanUp - q11EdgeS000G014082F04AtanDown)) = q11EdgeS000G014082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ab908c77b76f0535 : q11EdgeS000G014082F04AtanShifted.lo = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a44790a201245945 : q11EdgeS000G014082F04AtanShifted.hi = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanShifted_exact : atanS q11EdgeS000G014082F04AtanReduced = q11EdgeS000G014082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082F04AtanReduced q11EdgeS000G014082F04AtanRatio q11EdgeS000G014082F04AtanIndex q11EdgeS000G014082F04AtanSeries q11EdgeS000G014082F04AtanShifted
    q11EdgeS000G014082F04AtanIndex_exact q11EdgeS000G014082F04AtanRatio_exact q11EdgeS000G014082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04AtanSeries.lo = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a0894b45bf587d7
  have hBridge5 : q11EdgeS000G014082F04AtanSeries.hi = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a47e5b5ab9424bfb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082F04AtanSeries.lo) = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082F04AtanSeries.hi) = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082F04AtanShifted.lo = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab908c77b76f0535
  have hBridge17 : q11EdgeS000G014082F04AtanShifted.hi = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a44790a201245945
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082F04AtanSeries.lo) = q11EdgeS000G014082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082F04AtanSeries.hi) = q11EdgeS000G014082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_795a1131ceb023da : q11EdgeS000G014082F04AtanPositive.lo = N3.frac (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53e8b4cdf8109f11 : q11EdgeS000G014082F04AtanPositive.hi = N3.frac (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F04AtanPositive_exact : atanP q11EdgeS000G014082F04AtanMagnitude = q11EdgeS000G014082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082F04AtanMagnitude q11EdgeS000G014082F04AtanReduced q11EdgeS000G014082F04AtanShifted q11EdgeS000G014082F04AtanPositive
    q11EdgeS000G014082F04AtanReduced_exact q11EdgeS000G014082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04AtanMagnitude = N3.frac (34534690239463787682989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (34534690239463787682989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34407345411913787682988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082F04AtanShifted.lo = N3.frac (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab908c77b76f0535
  have hBridge24 : q11EdgeS000G014082F04AtanShifted.hi = N3.frac (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a44790a201245945
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (81446058679339239368071599680411054022724347098746093714930703552968444507514490145623683254882181204472803400523241676615650749816754263682838808073503839013 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F04AtanShifted.hi) = N3.frac (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (81446058659250787446788189671391286345476866446900053347882378365613646535909267556927179405548647202173544301052733516509730268507103280791528456159650049243 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F04AtanShifted.lo) = N3.frac (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082F04AtanPositive.lo = N3.frac (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_795a1131ceb023da
  have hBridge46 : q11EdgeS000G014082F04AtanPositive.hi = N3.frac (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53e8b4cdf8109f11
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F04AtanShifted.hi) = q11EdgeS000G014082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F04AtanShifted.lo) = q11EdgeS000G014082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082F04AtanValue_exact : atanI q11EdgeS000G014082F04AtanArgument = q11EdgeS000G014082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082F04AtanArgument q11EdgeS000G014082F04AtanMagnitude q11EdgeS000G014082F04AtanPositive q11EdgeS000G014082F04AtanValue
    q11EdgeS000G014082F04AtanMagnitude_exact q11EdgeS000G014082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04AtanArgument = N3.frac (34534690239463787682989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (34534690239463787682989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34534690239463787682989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F04AtanPositive.lo = N3.frac (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_795a1131ceb023da
  have hBridge10 : q11EdgeS000G014082F04AtanPositive.hi = N3.frac (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53e8b4cdf8109f11
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1723054454094 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 367616254758038066573271879844363524425713123515305889207832091826305583484329420009017866691224909960493767006795830429910809673276151910493666970487808868587535535676850176 rfl
  have hInt13 : (660200053383599868809446210375003823268272669637744401026134157139532587702917850412199429428562152116758147024894674495987743767466744387191261772172020257756089978710031151 : Int) * 1099511627776 < ((1723054454094 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53669116478195392097425634137348486464568707810436549198667507247666836112952195204458994191118955064825349240421150708975451244179298175469714530264882331412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G014082F04AtanPositive.lo) = N3.frac (1723054454094) 1099511627776 := root129_rdn_cert (1723054454094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1723054454096 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 367616257074078888005770101972265822731977025614044819936274068230080490290922295731598156449022148331185415310182647577356077345973090061267173978874051683696921888300204031 rfl
  have hInt17 : (660200053383983025624626432740695407883351000817498046994568879383383490713195382102574641712883809788511476060054961557932765871554957340502485953039392680872865199202075857 : Int) * 1099511627776 ≤ (1723054454096 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53669114162154570664927412009446188158304805711697618470225530843891929306359319481878704433321716694133700937034333561530183571482360024696207521878639516303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G014082F04AtanPositive.hi) = N3.frac (1723054454096) 1099511627776 := root129_rup_cert (1723054454096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082F04AtanValue.lo = N3.frac (861527227047) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G014082F04AtanValue.hi = N3.frac (107690903381) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723054454094 : Int) * 549755813888 = (861527227047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082F04AtanPositive.lo) = q11EdgeS000G014082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723054454096 : Int) * 68719476736 = (107690903381 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082F04AtanPositive.hi) = q11EdgeS000G014082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082F04 : EV := ⟨⟨((7123962413279 : Rat) / 1099511627776), ((7123962413501 : Rat) / 1099511627776)⟩, ⟨((2124706750019 : Rat) / 1099511627776), ((2124706750051 : Rat) / 1099511627776)⟩, ⟨((861527227047 : Rat) / 549755813888), ((107690903381 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G014082F04AtU_exact : edge q11EdgeS000G014082F04U q11EdgeS000G014082Y = q11EdgeS000G014082F04 := by
  refine q11Edge082_exact q11EdgeS000G014082F04U q11EdgeS000G014082Y q11EdgeS000G014082F04LogArgument q11EdgeS000G014082F04AtanArgument q11EdgeS000G014082F04LogValue q11EdgeS000G014082F04AtanValue q11EdgeS000G014082F04
    q11EdgeS000G014082F04LogArgument_exact q11EdgeS000G014082F04AtanArgument_exact q11EdgeS000G014082F04LogValue_exact q11EdgeS000G014082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F04U = N3.frac (34534690239463787682989) (5000618474289343805000) := rfl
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
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (34534690239463787682989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34534690239463787682989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082F04LogValue.lo = N3.frac (2124706750019) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G014082F04LogValue.hi = N3.frac (2124706750051) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124706750019 : Int) * (1099511627776 : Int) = (2124706750019 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) = N3.frac (2124706750019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124706750051 : Int) * (1099511627776 : Int) = (2124706750051 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) = N3.frac (2124706750051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082F04AtanValue.lo = N3.frac (861527227047) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G014082F04AtanValue.hi = N3.frac (107690903381) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124706750019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025195122243 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025195122243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34534690239463787682989 : Int) * (1025195122243 : Int) * (5498238158552614011846451527680000 : Int) = (35404795981671216756433705586624327 : Int) * 5000618474289343805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) - (1 : Rat))) = N3.frac (35404795981671216756433705586624327) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (861527227047 : Int) * (4295498561369229696755040256 : Int) = (171423493996765485538828125 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.lo) = N3.frac (171423493996765485538828125) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (134103369720795463703571988480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35404795981671216756433705586624327 : Int) * 4295498561369229696755040256 + (171423493996765485538828125 : Int) * 5498238158552614011846451527680000) * (134103369720795463703571988480000 : Int) = (868883367170416501900570867966447 : Int) * 5498238158552614011846451527680000 * 4295498561369229696755040256 := rfl
  have hBridge57 : ((q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.lo)) = N3.frac (868883367170416501900570867966447) (134103369720795463703571988480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124706750051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025195122275 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025195122275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219929526342104560473858061107200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34534690239463787682989 : Int) * (1025195122275 : Int) * (219929526342104560473858061107200 : Int) = (1416191839311053073763861871699199 : Int) * 5000618474289343805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) - (1 : Rat))) = N3.frac (1416191839311053073763861871699199) (219929526342104560473858061107200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536937320171153712094380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (107690903381 : Int) * (536937320171153712094380032 : Int) = (21427936749620557728984375 : Int) * 1000123694857868761 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.hi) = N3.frac (21427936749620557728984375) (536937320171153712094380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219929526342104560473858061107200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536937320171153712094380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219929526342104560473858061107200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1416191839311053073763861871699199 : Int) * 536937320171153712094380032 + (21427936749620557728984375 : Int) * 219929526342104560473858061107200) * (219929526342104560473858061107200 : Int) = (1424968722203697654209653871699199 : Int) * 219929526342104560473858061107200 * 536937320171153712094380032 := rfl
  have hBridge77 : ((q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.hi)) = N3.frac (1424968722203697654209653871699199) (219929526342104560473858061107200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (134103369720795463703571988480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7123962413279 : Int) * 134103369720795463703571988480000 ≤ (868883367170416501900570867966447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32499159333918596947728895311872 rfl
  have hInt80 : (868883367170416501900570867966447 : Int) * 1099511627776 < ((7123962413279 : Int)+1) * 134103369720795463703571988480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101604210386876866755843093168127 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.lo))) = N3.frac (7123962413279) 1099511627776 := root129_rdn_cert (7123962413279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219929526342104560473858061107200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7123962413501 : Int)-1) * 219929526342104560473858061107200 < (1424968722203697654209653871699199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63330323506730583847957298151423 rfl
  have hInt84 : (1424968722203697654209653871699199 : Int) * 1099511627776 ≤ (7123962413501 : Int) * 219929526342104560473858061107200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156599202835373976625900762955776 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.hi))) = N3.frac (7123962413501) 1099511627776 := root129_rup_cert (7123962413501 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082F04.g.lo = N3.frac (7123962413279) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7123962413279 : Int) * 1099511627776 = (7123962413279 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.lo))) = q11EdgeS000G014082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082F04.g.hi = N3.frac (7123962413501) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7123962413501 : Int) * 1099511627776 = (7123962413501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F04AtanValue.hi))) = q11EdgeS000G014082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082F04.l.lo = N3.frac (2124706750019) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124706750019 : Int) * 1099511627776 = (2124706750019 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.lo) = q11EdgeS000G014082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082F04.l.hi = N3.frac (2124706750051) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124706750051 : Int) * 1099511627776 = (2124706750051 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F04LogValue.hi) = q11EdgeS000G014082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082F04.a.lo = N3.frac (861527227047) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861527227047 : Int) * 549755813888 = (861527227047 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G014082F04AtanValue.lo = q11EdgeS000G014082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082F04.a.hi = N3.frac (107690903381) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107690903381 : Int) * 68719476736 = (107690903381 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G014082F04AtanValue.hi = q11EdgeS000G014082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082F04_exact : edge (q11EdgeS000G014082X + frequencyEdge 4) q11EdgeS000G014082Y = q11EdgeS000G014082F04 := by
  rw [q11EdgeS000G014082F04U_exact]
  exact q11EdgeS000G014082F04AtU_exact

end Li2Lean.P0.Q11Data
end
