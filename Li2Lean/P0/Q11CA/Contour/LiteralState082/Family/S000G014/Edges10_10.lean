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
def q11EdgeS000G014082F01U : Rat := ((19532834816595756267989 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082F01LogArgument : Rat := ((381547852677519110641808956540896181186104121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082F01AtanArgument : Rat := ((19532834816595756267989 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082F01U_exact : q11EdgeS000G014082X + frequencyEdge 1 = q11EdgeS000G014082F01U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 2 + (3 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (19532834816595756267989 : Int) * 5000618474289343805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G014082X + frequencyEdge 1) = N3.frac (19532834816595756267989) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082F01U = N3.frac (19532834816595756267989) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532834816595756267989 : Int) * 5000618474289343805000 = (19532834816595756267989 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X + frequencyEdge 1) = q11EdgeS000G014082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082F01LogArgument_exact : q11EdgeS000G014082F01U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082F01LogArgument := by
  have hBridge1 : q11EdgeS000G014082F01U = N3.frac (19532834816595756267989) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532834816595756267989 : Int) * (19532834816595756267989 : Int) * (25006185125403884629324626977491878025000000 : Int) = (381531635972415371402806456540896181186104121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082F01U * q11EdgeS000G014082F01U) = N3.frac (381531635972415371402806456540896181186104121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01U ^ 2) = (q11EdgeS000G014082F01U * q11EdgeS000G014082F01U) := pow_two q11EdgeS000G014082F01U
  have hBridge8 : (q11EdgeS000G014082F01U ^ 2) = N3.frac (381531635972415371402806456540896181186104121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381531635972415371402806456540896181186104121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (381547852677519110641808956540896181186104121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082F01U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (381547852677519110641808956540896181186104121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082F01LogArgument = N3.frac (381547852677519110641808956540896181186104121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381547852677519110641808956540896181186104121 : Int) * 25006185125403884629324626977491878025000000 = (381547852677519110641808956540896181186104121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082F01U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082F01AtanArgument_exact : q11EdgeS000G014082F01U / q11EdgeS000G014082Y = q11EdgeS000G014082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G014082F01U = N3.frac (19532834816595756267989) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532834816595756267989 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (19532834816595756267989 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082F01U / q11EdgeS000G014082Y) = N3.frac (19532834816595756267989) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082F01AtanArgument = N3.frac (19532834816595756267989) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532834816595756267989 : Int) * 127344827550000000000 = (19532834816595756267989 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082F01U / q11EdgeS000G014082Y) = q11EdgeS000G014082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082F01LogK : Int := 4
def q11EdgeS000G014082F01LogDown : Rat := ((262132834879 : Rat) / 274877906944)
def q11EdgeS000G014082F01LogUp : Rat := ((1048531339517 : Rat) / 1099511627776)
def q11EdgeS000G014082F01LogY : Rat := ((-12745072065 : Rat) / 537010741823)
theorem q11EdgeS000G014082F01LogK_exact : logRed q11EdgeS000G014082F01LogArgument = q11EdgeS000G014082F01LogK := by
  have hBridge1 : q11EdgeS000G014082F01LogArgument = N3.frac (381547852677519110641808956540896181186104121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8201693338871479693516274787828447941502281 : Int) * 381547852677519110641808956540896181186104121 + (-125142578369013893875766037454148053884950257 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082F01LogArgument.num = (381547852677519110641808956540896181186104121 : Int) ∧ q11EdgeS000G014082F01LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (8201693338871479693516274787828447941502281) (-125142578369013893875766037454148053884950257) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381547852677519110641808956540896181186104121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381547852677519110641808956540896181186104121 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381547852677519110641808956540896181186104121 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400098962006462154069194031639870048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381547852677519110641808956540896181186104121 : Int) * 1 * (400098962006462154069194031639870048400000000 : Int) = (381547852677519110641808956540896181186104121 : Int) * 25006185125403884629324626977491878025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082F01LogArgument / pow2z (4 : Int)) = N3.frac (381547852677519110641808956540896181186104121) (400098962006462154069194031639870048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400098962006462154069194031639870048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400098962006462154069194031639870048399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381547852677519110641808956540896181186104121 : Int) * 3 ≤ (4 : Int) * 400098962006462154069194031639870048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455752289993291284351349256936791650041687637 rfl
  have hBridge42 : (q11EdgeS000G014082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400098962006462154069194031639870048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400098962006462154069194031639870048399999999 rfl
  have hInt45 : (2 : Int) * 400098962006462154069194031639870048400000000 ≤ (381547852677519110641808956540896181186104121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344445634019633023787038806342948446758312363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G014082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381547852677519110641808956540896181186104121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G014082F01LogDown_exact : rdn (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK) = q11EdgeS000G014082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogArgument = N3.frac (381547852677519110641808956540896181186104121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400098962006462154069194031639870048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381547852677519110641808956540896181186104121 : Int) * 1 * (400098962006462154069194031639870048400000000 : Int) = (381547852677519110641808956540896181186104121 : Int) * 25006185125403884629324626977491878025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK) = N3.frac (381547852677519110641808956540896181186104121) (400098962006462154069194031639870048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400098962006462154069194031639870048400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048531339516 : Int) * 400098962006462154069194031639870048400000000 ≤ (381547852677519110641808956540896181186104121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299523888792421741631374528735815898131664896 rfl
  have hInt18 : (381547852677519110641808956540896181186104121 : Int) * 1099511627776 < ((1048531339516 : Int)+1) * 400098962006462154069194031639870048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100575073214040412437819502904054150268335103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK)) = N3.frac (1048531339516) 1099511627776 := root129_rdn_cert (1048531339516 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F01LogDown = N3.frac (262132834879) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048531339516 : Int) * 274877906944 = (262132834879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK)) = q11EdgeS000G014082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F01LogUp_exact : rup (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK) = q11EdgeS000G014082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogArgument = N3.frac (381547852677519110641808956540896181186104121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400098962006462154069194031639870048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381547852677519110641808956540896181186104121 : Int) * 1 * (400098962006462154069194031639870048400000000 : Int) = (381547852677519110641808956540896181186104121 : Int) * 25006185125403884629324626977491878025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK) = N3.frac (381547852677519110641808956540896181186104121) (400098962006462154069194031639870048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400098962006462154069194031639870048400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048531339517 : Int)-1) * 400098962006462154069194031639870048400000000 < (381547852677519110641808956540896181186104121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299523888792421741631374528735815898131664895 rfl
  have hInt18 : (381547852677519110641808956540896181186104121 : Int) * 1099511627776 ≤ (1048531339517 : Int) * 400098962006462154069194031639870048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100575073214040412437819502904054150268335104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK)) = N3.frac (1048531339517) 1099511627776 := root129_rup_cert (1048531339517 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F01LogUp = N3.frac (1048531339517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048531339517 : Int) * 1099511627776 = (1048531339517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082F01LogArgument / pow2z q11EdgeS000G014082F01LogK)) = q11EdgeS000G014082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F01LogY_exact : logCoordinate q11EdgeS000G014082F01LogDown = q11EdgeS000G014082F01LogY := by
  have hBridge1 : q11EdgeS000G014082F01LogDown = N3.frac (262132834879) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((262132834879 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-12745072065 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082F01LogDown - (1 : Rat)) = N3.frac (-12745072065) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((262132834879 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (537010741823 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082F01LogDown + (1 : Rat)) = N3.frac (537010741823) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12745072065 : Int) * 274877906944 * (537010741823 : Int) = (-12745072065 : Int) * 274877906944 * (537010741823 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082F01LogDown - (1 : Rat)) / (q11EdgeS000G014082F01LogDown + (1 : Rat))) = N3.frac (-12745072065) (537010741823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082F01LogDown = ((q11EdgeS000G014082F01LogDown - (1 : Rat)) / (q11EdgeS000G014082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082F01LogDown = N3.frac (-12745072065) (537010741823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt23 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12745072065 : Int) * 537010741823 = (-12745072065 : Int) * 537010741823 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082F01LogDown = q11EdgeS000G014082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082F01LogH0 : Rat := ((13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068 : Rat) / 13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543)
def q11EdgeS000G014082F01LogH1 : Rat := ((48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247 : Rat) / 145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701)
def q11EdgeS000G014082F01LogH2 : Rat := ((167946381935071567577262347876057159629081155488278253450474960152975648 : Rat) / 839394041876635028505851840950574206990721103780689356212081939062110115)
def q11EdgeS000G014082F01LogH3 : Rat := ((83199784749192919275080005769247346798290855941 : Rat) / 582143338169790711886851827401833459359221735687)
def q11EdgeS000G014082F01LogH4 : Rat := ((288513439720332251388604 : Rat) / 2595424831499598852269961)
def q11EdgeS000G014082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F01LogP1 : Rat := ((162436861942043364225 : Rat) / 288380536833288761363329)
def q11EdgeS000G014082F01LogP2 : Rat := ((26385734117578455908623095530356009850625 : Rat) / 83163334024255815983835975343119065622745962241)
def q11EdgeS000G014082F01LogP3 : Rat := ((4286015850096555034693608784594290553570740019755014718890625 : Rat) / 23982686910761000814452909741444977342592031536591124463202341116060289)
def q11EdgeS000G014082F01LogP4 : Rat := ((696206964923543737296007903697150527589202175069000094678247553426242034812890625 : Rat) / 6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081)
def q11EdgeS000G014082F01LogP5 : Rat := ((113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625 : Rat) / 1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649)
def q11EdgeS000G014082F01LogP6 : Rat := ((18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625 : Rat) / 575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521)
theorem q11EdgeS000G014082F01LogH6_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 6 0 = q11EdgeS000G014082F01LogH6 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082F01LogH5_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 5 1 = q11EdgeS000G014082F01LogH5 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162436861942043364225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 288380536833288761363329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH6)) = q11EdgeS000G014082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 5 0 q11EdgeS000G014082F01LogH6 q11EdgeS000G014082F01LogH5 q11EdgeS000G014082F01LogH6_exact hBridge32
theorem q11EdgeS000G014082F01LogH4_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 4 2 = q11EdgeS000G014082F01LogH4 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH4 = N3.frac (288513439720332251388604) (2595424831499598852269961) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162436861942043364225 : Int) * (1 : Int) * (288380536833288761363329 : Int) = (14766987449276669475 : Int) * 288380536833288761363329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH5) = N3.frac (14766987449276669475) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2595424831499598852269961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288380536833288761363329 + (14766987449276669475 : Int) * 9) * (2595424831499598852269961 : Int) = (288513439720332251388604 : Int) * 9 * 288380536833288761363329 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH5)) = N3.frac (288513439720332251388604) (2595424831499598852269961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2595424831499598852269961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2595424831499598852269961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288513439720332251388604 : Int) * 2595424831499598852269961 = (288513439720332251388604 : Int) * 2595424831499598852269961 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH5)) = q11EdgeS000G014082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 4 1 q11EdgeS000G014082F01LogH5 q11EdgeS000G014082F01LogH4 q11EdgeS000G014082F01LogH5_exact hBridge32
theorem q11EdgeS000G014082F01LogH3_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 3 3 = q11EdgeS000G014082F01LogH3 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH3 = N3.frac (83199784749192919275080005769247346798290855941) (582143338169790711886851827401833459359221735687) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F01LogH4 = N3.frac (288513439720332251388604) (2595424831499598852269961) := rfl
  have hInt19 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2595424831499598852269961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83163334024255815983835975343119065622745962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162436861942043364225 : Int) * (288513439720332251388604 : Int) * (83163334024255815983835975343119065622745962241 : Int) = (5207246419586184463432918018325882220699100 : Int) * 288380536833288761363329 * 2595424831499598852269961 := rfl
  have hBridge23 : ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH4) = N3.frac (5207246419586184463432918018325882220699100) (83163334024255815983835975343119065622745962241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83163334024255815983835975343119065622745962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (582143338169790711886851827401833459359221735687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83163334024255815983835975343119065622745962241 + (5207246419586184463432918018325882220699100 : Int) * 7) * (582143338169790711886851827401833459359221735687 : Int) = (83199784749192919275080005769247346798290855941 : Int) * 7 * 83163334024255815983835975343119065622745962241 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH4)) = N3.frac (83199784749192919275080005769247346798290855941) (582143338169790711886851827401833459359221735687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (582143338169790711886851827401833459359221735687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582143338169790711886851827401833459359221735687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83199784749192919275080005769247346798290855941 : Int) * 582143338169790711886851827401833459359221735687 = (83199784749192919275080005769247346798290855941 : Int) * 582143338169790711886851827401833459359221735687 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH4)) = q11EdgeS000G014082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 3 2 q11EdgeS000G014082F01LogH4 q11EdgeS000G014082F01LogH3 q11EdgeS000G014082F01LogH4_exact hBridge32
theorem q11EdgeS000G014082F01LogH2_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 2 4 = q11EdgeS000G014082F01LogH2 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH2 = N3.frac (167946381935071567577262347876057159629081155488278253450474960152975648) (839394041876635028505851840950574206990721103780689356212081939062110115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F01LogH3 = N3.frac (83199784749192919275080005769247346798290855941) (582143338169790711886851827401833459359221735687) := rfl
  have hInt19 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (582143338169790711886851827401833459359221735687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167878808375327005701170368190114841398144220756137871242416387812422023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162436861942043364225 : Int) * (83199784749192919275080005769247346798290855941 : Int) * (167878808375327005701170368190114841398144220756137871242416387812422023 : Int) = (13514711948912375218395937188463646187386946428076441611714468110725 : Int) * 288380536833288761363329 * 582143338169790711886851827401833459359221735687 := rfl
  have hBridge23 : ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH3) = N3.frac (13514711948912375218395937188463646187386946428076441611714468110725) (167878808375327005701170368190114841398144220756137871242416387812422023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167878808375327005701170368190114841398144220756137871242416387812422023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (839394041876635028505851840950574206990721103780689356212081939062110115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167878808375327005701170368190114841398144220756137871242416387812422023 + (13514711948912375218395937188463646187386946428076441611714468110725 : Int) * 5) * (839394041876635028505851840950574206990721103780689356212081939062110115 : Int) = (167946381935071567577262347876057159629081155488278253450474960152975648 : Int) * 5 * 167878808375327005701170368190114841398144220756137871242416387812422023 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH3)) = N3.frac (167946381935071567577262347876057159629081155488278253450474960152975648) (839394041876635028505851840950574206990721103780689356212081939062110115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (839394041876635028505851840950574206990721103780689356212081939062110115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (839394041876635028505851840950574206990721103780689356212081939062110115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167946381935071567577262347876057159629081155488278253450474960152975648 : Int) * 839394041876635028505851840950574206990721103780689356212081939062110115 = (167946381935071567577262347876057159629081155488278253450474960152975648 : Int) * 839394041876635028505851840950574206990721103780689356212081939062110115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH3)) = q11EdgeS000G014082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 2 3 q11EdgeS000G014082F01LogH3 q11EdgeS000G014082F01LogH2 q11EdgeS000G014082F01LogH3_exact hBridge32
theorem q11EdgeS000G014082F01LogH1_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 1 5 = q11EdgeS000G014082F01LogH1 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH1 = N3.frac (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247) (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F01LogH2 = N3.frac (167946381935071567577262347876057159629081155488278253450474960152975648) (839394041876635028505851840950574206990721103780689356212081939062110115) := rfl
  have hInt19 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (839394041876635028505851840950574206990721103780689356212081939062110115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48412980882209615369606469724750045877406957127474705222325975308407629517888879722282984194567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162436861942043364225 : Int) * (167946381935071567577262347876057159629081155488278253450474960152975648 : Int) * (48412980882209615369606469724750045877406957127474705222325975308407629517888879722282984194567 : Int) = (5456136651210581179026291159821079375061407439429261329357107983948417991438585617283878560 : Int) * 288380536833288761363329 * 839394041876635028505851840950574206990721103780689356212081939062110115 := rfl
  have hBridge23 : ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH2) = N3.frac (5456136651210581179026291159821079375061407439429261329357107983948417991438585617283878560) (48412980882209615369606469724750045877406957127474705222325975308407629517888879722282984194567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48412980882209615369606469724750045877406957127474705222325975308407629517888879722282984194567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48412980882209615369606469724750045877406957127474705222325975308407629517888879722282984194567 + (5456136651210581179026291159821079375061407439429261329357107983948417991438585617283878560 : Int) * 3) * (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 : Int) = (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247 : Int) * 3 * 48412980882209615369606469724750045877406957127474705222325975308407629517888879722282984194567 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH2)) = N3.frac (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247) (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247 : Int) * 145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 = (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247 : Int) * 145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH2)) = q11EdgeS000G014082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 1 4 q11EdgeS000G014082F01LogH2 q11EdgeS000G014082F01LogH1 q11EdgeS000G014082F01LogH2_exact hBridge32
theorem q11EdgeS000G014082F01LogH0_exact : hsum (q11EdgeS000G014082F01LogY ^ 2) 0 6 = q11EdgeS000G014082F01LogH0 := by
  have hBridge1 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt2 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge6 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge8 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F01LogH0 = N3.frac (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068) (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F01LogH1 = N3.frac (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247) (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701) := rfl
  have hInt19 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162436861942043364225 : Int) * (48429349292163247113143548598229509115532141349792993006314046632359474771863195479134835830247 : Int) * (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) = (2622237174971372298347812538354373118376279010444959807339276851389358420657199986233357589546214357528651630904525 : Int) * 288380536833288761363329 * 145238942646628846108819409174250137632220871382424115666977925925222888553666639166848952583701 := rfl
  have hBridge23 : ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH1) = N3.frac (2622237174971372298347812538354373118376279010444959807339276851389358420657199986233357589546214357528651630904525) (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 + (2622237174971372298347812538354373118376279010444959807339276851389358420657199986233357589546214357528651630904525 : Int) * 1) * (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) = (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068 : Int) * 1 * 13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH1)) = N3.frac (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068) (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068 : Int) * 13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 = (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068 : Int) * 13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F01LogY ^ 2) * q11EdgeS000G014082F01LogH1)) = q11EdgeS000G014082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 0 5 q11EdgeS000G014082F01LogH1 q11EdgeS000G014082F01LogH0 q11EdgeS000G014082F01LogH1_exact hBridge32
theorem q11EdgeS000G014082F01LogP0_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F01LogP0 := by
  have hBridge1 : q11EdgeS000G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082F01LogP1_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F01LogP1 := by
  have hBridge1 : q11EdgeS000G014082F01LogP1 = N3.frac (162436861942043364225) (288380536833288761363329) := rfl
  have hBridge2 : q11EdgeS000G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt4 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge8 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge10 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (162436861942043364225 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 1 * 288380536833288761363329 := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogP0 * (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162436861942043364225 : Int) * 288380536833288761363329 = (162436861942043364225 : Int) * 288380536833288761363329 := rfl
  have hBridge19 : (q11EdgeS000G014082F01LogP0 * (q11EdgeS000G014082F01LogY ^ 2)) = q11EdgeS000G014082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 0 q11EdgeS000G014082F01LogP0 q11EdgeS000G014082F01LogP1 q11EdgeS000G014082F01LogP0_exact hBridge19
theorem q11EdgeS000G014082F01LogP2_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F01LogP2 := by
  have hBridge1 : q11EdgeS000G014082F01LogP2 = N3.frac (26385734117578455908623095530356009850625) (83163334024255815983835975343119065622745962241) := rfl
  have hBridge2 : q11EdgeS000G014082F01LogP1 = N3.frac (162436861942043364225) (288380536833288761363329) := rfl
  have hBridge3 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt4 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge8 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge10 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge9.trans hBridge8
  have hInt11 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83163334024255815983835975343119065622745962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162436861942043364225 : Int) * (162436861942043364225 : Int) * (83163334024255815983835975343119065622745962241 : Int) = (26385734117578455908623095530356009850625 : Int) * 288380536833288761363329 * 288380536833288761363329 := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogP1 * (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (26385734117578455908623095530356009850625) (83163334024255815983835975343119065622745962241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83163334024255815983835975343119065622745962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83163334024255815983835975343119065622745962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26385734117578455908623095530356009850625 : Int) * 83163334024255815983835975343119065622745962241 = (26385734117578455908623095530356009850625 : Int) * 83163334024255815983835975343119065622745962241 := rfl
  have hBridge19 : (q11EdgeS000G014082F01LogP1 * (q11EdgeS000G014082F01LogY ^ 2)) = q11EdgeS000G014082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 1 q11EdgeS000G014082F01LogP1 q11EdgeS000G014082F01LogP2 q11EdgeS000G014082F01LogP1_exact hBridge19
theorem q11EdgeS000G014082F01LogP3_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F01LogP3 := by
  have hBridge1 : q11EdgeS000G014082F01LogP3 = N3.frac (4286015850096555034693608784594290553570740019755014718890625) (23982686910761000814452909741444977342592031536591124463202341116060289) := rfl
  have hBridge2 : q11EdgeS000G014082F01LogP2 = N3.frac (26385734117578455908623095530356009850625) (83163334024255815983835975343119065622745962241) := rfl
  have hBridge3 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt4 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge8 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge10 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge9.trans hBridge8
  have hInt11 : (83163334024255815983835975343119065622745962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23982686910761000814452909741444977342592031536591124463202341116060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26385734117578455908623095530356009850625 : Int) * (162436861942043364225 : Int) * (23982686910761000814452909741444977342592031536591124463202341116060289 : Int) = (4286015850096555034693608784594290553570740019755014718890625 : Int) * 83163334024255815983835975343119065622745962241 * 288380536833288761363329 := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogP2 * (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (4286015850096555034693608784594290553570740019755014718890625) (23982686910761000814452909741444977342592031536591124463202341116060289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23982686910761000814452909741444977342592031536591124463202341116060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23982686910761000814452909741444977342592031536591124463202341116060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4286015850096555034693608784594290553570740019755014718890625 : Int) * 23982686910761000814452909741444977342592031536591124463202341116060289 = (4286015850096555034693608784594290553570740019755014718890625 : Int) * 23982686910761000814452909741444977342592031536591124463202341116060289 := rfl
  have hBridge19 : (q11EdgeS000G014082F01LogP2 * (q11EdgeS000G014082F01LogY ^ 2)) = q11EdgeS000G014082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 2 q11EdgeS000G014082F01LogP2 q11EdgeS000G014082F01LogP3 q11EdgeS000G014082F01LogP2_exact hBridge19
theorem q11EdgeS000G014082F01LogP4_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F01LogP4 := by
  have hBridge1 : q11EdgeS000G014082F01LogP4 = N3.frac (696206964923543737296007903697150527589202175069000094678247553426242034812890625) (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081) := rfl
  have hBridge2 : q11EdgeS000G014082F01LogP3 = N3.frac (4286015850096555034693608784594290553570740019755014718890625) (23982686910761000814452909741444977342592031536591124463202341116060289) := rfl
  have hBridge3 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt4 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge8 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge10 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge9.trans hBridge8
  have hInt11 : (23982686910761000814452909741444977342592031536591124463202341116060289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4286015850096555034693608784594290553570740019755014718890625 : Int) * (162436861942043364225 : Int) * (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 : Int) = (696206964923543737296007903697150527589202175069000094678247553426242034812890625 : Int) * 23982686910761000814452909741444977342592031536591124463202341116060289 * 288380536833288761363329 := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogP3 * (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (696206964923543737296007903697150527589202175069000094678247553426242034812890625) (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (696206964923543737296007903697150527589202175069000094678247553426242034812890625 : Int) * 6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 = (696206964923543737296007903697150527589202175069000094678247553426242034812890625 : Int) * 6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 := rfl
  have hBridge19 : (q11EdgeS000G014082F01LogP3 * (q11EdgeS000G014082F01LogY ^ 2)) = q11EdgeS000G014082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 3 q11EdgeS000G014082F01LogP3 q11EdgeS000G014082F01LogP4 q11EdgeS000G014082F01LogP3_exact hBridge19
theorem q11EdgeS000G014082F01LogP5_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F01LogP5 := by
  have hBridge1 : q11EdgeS000G014082F01LogP5 = N3.frac (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625) (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649) := rfl
  have hBridge2 : q11EdgeS000G014082F01LogP4 = N3.frac (696206964923543737296007903697150527589202175069000094678247553426242034812890625) (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081) := rfl
  have hBridge3 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt4 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge8 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge10 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge9.trans hBridge8
  have hInt11 : (6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (696206964923543737296007903697150527589202175069000094678247553426242034812890625 : Int) * (162436861942043364225 : Int) * (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 : Int) = (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625 : Int) * 6916140126029945052800924246392863696772422446782100746046567901201089931126982817468997742081 * 288380536833288761363329 := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogP4 * (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625) (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625 : Int) * 1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 = (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625 : Int) * 1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 := rfl
  have hBridge19 : (q11EdgeS000G014082F01LogP4 * (q11EdgeS000G014082F01LogY ^ 2)) = q11EdgeS000G014082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 4 q11EdgeS000G014082F01LogP4 q11EdgeS000G014082F01LogP5 q11EdgeS000G014082F01LogP4_exact hBridge19
theorem q11EdgeS000G014082F01LogP6_exact : (q11EdgeS000G014082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F01LogP6 := by
  have hBridge1 : q11EdgeS000G014082F01LogP6 = N3.frac (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625) (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521) := rfl
  have hBridge2 : q11EdgeS000G014082F01LogP5 = N3.frac (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625) (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649) := rfl
  have hBridge3 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hInt4 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge8 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge10 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge9.trans hBridge8
  have hInt11 : (1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113089674644374701116023863899016316607137397368946529573925608257028395318291147335573177771962890625 : Int) * (162436861942043364225 : Int) * (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 : Int) = (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625 : Int) * 1994480202358764945411989873267065750470847769864498062083181775125979454777182498498369381467574359914667532273547649 * 288380536833288761363329 := rfl
  have hBridge15 : (q11EdgeS000G014082F01LogP5 * (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625) (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625 : Int) * 575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 = (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625 : Int) * 575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 := rfl
  have hBridge19 : (q11EdgeS000G014082F01LogP5 * (q11EdgeS000G014082F01LogY ^ 2)) = q11EdgeS000G014082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01LogY ^ 2) 5 q11EdgeS000G014082F01LogP5 q11EdgeS000G014082F01LogP6 q11EdgeS000G014082F01LogP5_exact hBridge19
def q11EdgeS000G014082F01LogPositive : QI := ⟨((2996293514661 : Rat) / 1099511627776), ((2996293514663 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082F01LogPositive_exact : logPos q11EdgeS000G014082F01LogArgument q11EdgeS000G014082F01LogK = q11EdgeS000G014082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082F01LogArgument q11EdgeS000G014082F01LogK q11EdgeS000G014082F01LogDown q11EdgeS000G014082F01LogUp q11EdgeS000G014082F01LogY q11EdgeS000G014082F01LogH0 q11EdgeS000G014082F01LogP6 q11EdgeS000G014082F01LogPositive
    q11EdgeS000G014082F01LogDown_exact q11EdgeS000G014082F01LogUp_exact q11EdgeS000G014082F01LogY_exact q11EdgeS000G014082F01LogH0_exact q11EdgeS000G014082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01LogDown = N3.frac (262132834879) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082F01LogUp = N3.frac (1048531339517) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082F01LogY = N3.frac (-12745072065) (537010741823) := rfl
  have hBridge7 : q11EdgeS000G014082F01LogH0 = N3.frac (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068) (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543) := rfl
  have hBridge8 : q11EdgeS000G014082F01LogP6 = N3.frac (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625) (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (262132834879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262132834878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (537010741823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537010741822 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12745072065 : Int) * 1 < (0 : Int) * 537010741823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12745072064 rfl
  have hBridge16 : q11EdgeS000G014082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082F01LogY) = N3.frac (12745072065) (537010741823) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12745072065) (537010741823))
  have hInt18 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12745072065 : Int) * (13963983653686325990182276925407814626414310668061931394389611702733245541860934689474819027862566733760201377545738068 : Int) * (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) = (-177971977980714227649955601900109226927811442011747609504581537838702571902357586825614965512941655937645434985732704510273870420 : Int) * 537010741823 * 13961361416511354617883929112869460253295934389051486434582272425881856183440277489488585670273020519402672725914833543 := rfl
  have hBridge22 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0) = N3.frac (-177971977980714227649955601900109226927811442011747609504581537838702571902357586825614965512941655937645434985732704510273870420) (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-177971977980714227649955601900109226927811442011747609504581537838702571902357586825614965512941655937645434985732704510273870420 : Int) * (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) = (-355943955961428455299911203800218453855622884023495219009163075677405143804715173651229931025883311875290869971465409020547740840 : Int) * 1 * 7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) = N3.frac (-355943955961428455299911203800218453855622884023495219009163075677405143804715173651229931025883311875290869971465409020547740840) (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308872077140307296512965497164108630910563683891307992618368383858614257788193601035728739850634830624491414339389157004552464978801541792914325893438783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12745072065 : Int) * (18369931867278895318197537163665414260258425589076784605085195516746709565700777884275252747111127168585239491230712890625 : Int) * (308872077140307296512965497164108630910563683891307992618368383858614257788193601035728739850634830624491414339389157004552464978801541792914325893438783 : Int) = (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * 537010741823 * 575169271459587036643137396774725877158878442227566235337332614313555259424760039444259881922937082932414186266736667948748137343088682763521 := rfl
  have hBridge32 : ((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) = N3.frac (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625) (308872077140307296512965497164108630910563683891307992618368383858614257788193601035728739850634830624491414339389157004552464978801541792914325893438783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (537010741823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12745072065 : Int) * (-12745072065 : Int) * (288380536833288761363329 : Int) = (162436861942043364225 : Int) * 537010741823 * 537010741823 := rfl
  have hBridge37 : (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) = N3.frac (162436861942043364225) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082F01LogY ^ 2) = (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogY) := pow_two q11EdgeS000G014082F01LogY
  have hBridge39 : (q11EdgeS000G014082F01LogY ^ 2) = N3.frac (162436861942043364225) (288380536833288761363329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 288380536833288761363329 - (162436861942043364225 : Int) * 1) * (288380536833288761363329 : Int) = (288218099971346717999104 : Int) * 1 * 288380536833288761363329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2)) = N3.frac (288218099971346717999104) (288380536833288761363329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (308872077140307296512965497164108630910563683891307992618368383858614257788193601035728739850634830624491414339389157004552464978801541792914325893438783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (288380536833288761363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (308698097954668993363470557412022811674275629811693482390240702018440162787450451120813177732420701274528012969829180225169637940032596614691578034782208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (288218099971346717999104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * 288380536833288761363329 * (308698097954668993363470557412022811674275629811693482390240702018440162787450451120813177732420701274528012969829180225169637940032596614691578034782208 : Int) = (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * 308872077140307296512965497164108630910563683891307992618368383858614257788193601035728739850634830624491414339389157004552464978801541792914325893438783 * (288218099971346717999104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))) = N3.frac (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625) (308698097954668993363470557412022811674275629811693482390240702018440162787450451120813177732420701274528012969829180225169637940032596614691578034782208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (308698097954668993363470557412022811674275629811693482390240702018440162787450451120813177732420701274528012969829180225169637940032596614691578034782208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * (154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 : Int) = (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * 1 * 308698097954668993363470557412022811674275629811693482390240702018440162787450451120813177732420701274528012969829180225169637940032596614691578034782208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2)))) = N3.frac (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625) (154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G014082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G014082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048531339517 : Int) * 274877906944 - (262132834879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G014082F01LogUp - q11EdgeS000G014082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048531339516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (262132834879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1048531339516 : Int) = (1 : Int) * 1099511627776 * (262132834879 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082F01LogUp - q11EdgeS000G014082F01LogDown) / q11EdgeS000G014082F01LogDown) = N3.frac (1) (1048531339516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-355943955961428455299911203800218453855622884023495219009163075677405143804715173651229931025883311875290869971465409020547740840 : Int) * 154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 - (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * 7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889) * (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) = (-51294745341743810064537893183812042834892856265014020762901367608539346661280822506995632881492595521675067104939626167722557913272971989709456787338055 : Int) * 7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 * 154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) = N3.frac (-51294745341743810064537893183812042834892856265014020762901367608539346661280822506995632881492595521675067104939626167722557913272971989709456787338055) (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51294745341743810064537893183812042834892856265014020762901367608539346661280822506995632881492595521675067104939626167722557913272971989709456787338055 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728) * (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 : Int) = (1403966084498981974487967402354590448705417846265878657818349004903034275954393901421899969220654404308140011451612317829925292786953194331665298858262572250924062468877 : Int) * 1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogK : Rat) * L2.lo)) = N3.frac (1403966084498981974487967402354590448705417846265878657818349004903034275954393901421899969220654404308140011451612317829925292786953194331665298858262572250924062468877) (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-355943955961428455299911203800218453855622884023495219009163075677405143804715173651229931025883311875290869971465409020547740840 : Int) * 154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 + (234126105477609536284018717056431404295072299656223696610293382325551727766481266361646326558020536326998281411019371332340087890625 : Int) * 7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889) * (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) = (-51294745341743810061260127707125509326916594226223981102770355413352214908736715154437908692761857792612018533127338659144581973518700791056695556869305 : Int) * 7497401051139772624052465475411975146784063207014475019575847476547893374025462982847233475684402428067330045392414317245993368889 * 154349048977334496681735278706011405837137814905846741195120351009220081393725225560406588866210350637264006484914590112584818970016298307345789017391104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) = N3.frac (-51294745341743810061260127707125509326916594226223981102770355413352214908736715154437908692761857792612018533127338659144581973518700791056695556869305) (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048531339516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51294745341743810061260127707125509326916594226223981102770355413352214908736715154437908692761857792612018533127338659144581973518700791056695556869305 : Int) * 1048531339516 + (1 : Int) * 1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728) * (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) = (-51294745340713375107031604604879703176354561413993505869230385877106223718232480625825605992519058536863509104460069058152626294188982061251539753536697 : Int) * 1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 * 1048531339516 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogUp - q11EdgeS000G014082F01LogDown) / q11EdgeS000G014082F01LogDown)) = N3.frac (-51294745340713375107031604604879703176354561413993505869230385877106223718232480625825605992519058536863509104460069058152626294188982061251539753536697) (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51294745340713375107031604604879703176354561413993505869230385877106223718232480625825605992519058536863509104460069058152626294188982061251539753536697 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728) * (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 : Int) = (1403966084499473324166878641001239668964906372922405621174896761359789356986437220985492970189586481382430736438992081875360875806525260854077738187868539940727034352883 : Int) * 1080443342841341476772146950942079840859964704340927188365842457064540569756076578922846122063472454460848045394402130788093732790114088151420523121737728 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogUp - q11EdgeS000G014082F01LogDown) / q11EdgeS000G014082F01LogDown)) + ((q11EdgeS000G014082F01LogK : Rat) * L2.hi)) = N3.frac (1403966084499473324166878641001239668964906372922405621174896761359789356986437220985492970189586481382430736438992081875360875806525260854077738187868539940727034352883) (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996293514661 : Int) * 515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 ≤ (1403966084498981974487967402354590448705417846265878657818349004903034275954393901421899969220654404308140011451612317829925292786953194331665298858262572250924062468877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446828380087426345491554474977578576680485218260008459710479927136716615427325943693762802014097751735322603700071287170899495076657892102831824526324245321659608727552 rfl
  have hInt115 : (1403966084498981974487967402354590448705417846265878657818349004903034275954393901421899969220654404308140011451612317829925292786953194331665298858262572250924062468877 : Int) * 1099511627776 < ((2996293514661 : Int)+1) * 515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68367153112523623214646578137350546654382595012909854444069889502487681522097168661872899195672667605215442848010173203977353520923059660044935537675754678340391272447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogK : Rat) * L2.lo))) = N3.frac (2996293514661) 1099511627776 := root129_rdn_cert (2996293514661 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996293514663 : Int)-1) * 515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 < (1403966084499473324166878641001239668964906372922405621174896761359789356986437220985492970189586481382430736438992081875360875806525260854077738187868539940727034352883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471877532154387320583036877454036506659545739979218515203523406998244627190589273849380369138414043927865979831666535597290775476933694065854787761252098227458128478207 rfl
  have hInt119 : (1403966084499473324166878641001239668964906372922405621174896761359789356986437220985492970189586481382430736438992081875360875806525260854077738187868539940727034352883 : Int) * 1099511627776 ≤ (2996293514663 : Int) * 515195533199949968706201053114929123334867813272918314154549816639204296949423112355635701209770419340538046548081460374876848597580951762876760064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43318001045562648123164175660892616675322073293699798951026409640959669758833838506255332071356375412672066716414924777586073120647257697021972302747901772541871521792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogUp - q11EdgeS000G014082F01LogDown) / q11EdgeS000G014082F01LogDown)) + ((q11EdgeS000G014082F01LogK : Rat) * L2.hi))) = N3.frac (2996293514663) 1099511627776 := root129_rup_cert (2996293514663 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082F01LogPositive.lo = N3.frac (2996293514661) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G014082F01LogPositive.hi = N3.frac (2996293514663) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996293514661 : Int) * 1099511627776 = (2996293514661 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogK : Rat) * L2.lo))) = q11EdgeS000G014082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996293514663 : Int) * 1099511627776 = (2996293514663 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082F01LogY * q11EdgeS000G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F01LogY) * q11EdgeS000G014082F01LogP6) / ((1 : Rat) - (q11EdgeS000G014082F01LogY ^ 2))))) + ((q11EdgeS000G014082F01LogUp - q11EdgeS000G014082F01LogDown) / q11EdgeS000G014082F01LogDown)) + ((q11EdgeS000G014082F01LogK : Rat) * L2.hi))) = q11EdgeS000G014082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082F01LogValue : QI := ⟨((2996293514661 : Rat) / 1099511627776), ((2996293514663 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082F01LogValue_exact : logI q11EdgeS000G014082F01LogArgument = q11EdgeS000G014082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082F01LogArgument q11EdgeS000G014082F01LogK q11EdgeS000G014082F01LogPositive q11EdgeS000G014082F01LogValue q11EdgeS000G014082F01LogK_exact q11EdgeS000G014082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01LogArgument = N3.frac (381547852677519110641808956540896181186104121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (381547852677519110641808956540896181186104121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381547852677519110641808956540896181186104120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F01LogPositive.lo = N3.frac (2996293514661) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082F01LogPositive.hi = N3.frac (2996293514663) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082F01LogValue.lo = N3.frac (2996293514661) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082F01LogValue.hi = N3.frac (2996293514663) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996293514661 : Int) * 1099511627776 = (2996293514661 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082F01LogPositive.lo = q11EdgeS000G014082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996293514663 : Int) * 1099511627776 = (2996293514663 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082F01LogPositive.hi = q11EdgeS000G014082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082F01AtanMagnitude : Rat := ((19532834816595756267989 : Rat) / 127344827550000000000)
def q11EdgeS000G014082F01AtanReduced : Rat := ((127344827550000000000 : Rat) / 19532834816595756267989)
def q11EdgeS000G014082F01AtanRatio : Rat := ((127344827550000000000 : Rat) / 19532834816595756267989)
def q11EdgeS000G014082F01AtanDown : Rat := ((7168294819 : Rat) / 1099511627776)
def q11EdgeS000G014082F01AtanUp : Rat := ((1792073705 : Rat) / 274877906944)
def q11EdgeS000G014082F01AtanIndex : Nat := 0
theorem q11EdgeS000G014082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082F01AtanArgument = q11EdgeS000G014082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082F01AtanArgument = N3.frac (19532834816595756267989) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (19532834816595756267989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532834816595756267989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082F01AtanMagnitude = N3.frac (19532834816595756267989) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532834816595756267989 : Int) * 127344827550000000000 = (19532834816595756267989 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082F01AtanArgument = q11EdgeS000G014082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082F01AtanMagnitude = q11EdgeS000G014082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G014082F01AtanMagnitude = N3.frac (19532834816595756267989) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (19532834816595756267989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19405489989045756267988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (19532834816595756267989 : Int) = (127344827550000000000 : Int) * 1 * (19532834816595756267989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082F01AtanMagnitude) = N3.frac (127344827550000000000) (19532834816595756267989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082F01AtanReduced = N3.frac (127344827550000000000) (19532834816595756267989) := rfl
  have hInt14 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 19532834816595756267989 = (127344827550000000000 : Int) * 19532834816595756267989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082F01AtanMagnitude) = q11EdgeS000G014082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082F01AtanIndex_exact : atIdx q11EdgeS000G014082F01AtanReduced = q11EdgeS000G014082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G014082F01AtanReduced = N3.frac (127344827550000000000) (19532834816595756267989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532834816595756267989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532834816595756267988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 19532834816595756267989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18514076196195756267988 rfl
  have hBridge13 : q11EdgeS000G014082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082F01AtanIndex]
theorem q11EdgeS000G014082F01AtanRatio_exact : (q11EdgeS000G014082F01AtanReduced - (q11EdgeS000G014082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082F01AtanReduced * ((q11EdgeS000G014082F01AtanIndex : Rat) / 4)) = q11EdgeS000G014082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G014082F01AtanReduced = N3.frac (127344827550000000000) (19532834816595756267989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 19532834816595756267989) * (19532834816595756267989 : Int) = (127344827550000000000 : Int) * 19532834816595756267989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082F01AtanReduced - ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (19532834816595756267989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532834816595756267989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082F01AtanReduced * ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082F01AtanReduced * ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (19532834816595756267989 : Int) = (127344827550000000000 : Int) * 19532834816595756267989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F01AtanReduced - ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F01AtanReduced * ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (19532834816595756267989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082F01AtanRatio = N3.frac (127344827550000000000) (19532834816595756267989) := rfl
  have hInt35 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532834816595756267989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 19532834816595756267989 = (127344827550000000000 : Int) * 19532834816595756267989 := rfl
  have hBridge38 : ((q11EdgeS000G014082F01AtanReduced - ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F01AtanReduced * ((q11EdgeS000G014082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082F01AtanDown_exact : rdn q11EdgeS000G014082F01AtanRatio = q11EdgeS000G014082F01AtanDown := by
  have hBridge1 : q11EdgeS000G014082F01AtanRatio = N3.frac (127344827550000000000) (19532834816595756267989) := rfl
  have hInt2 : 0 < (19532834816595756267989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7168294819 : Int) * 19532834816595756267989 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12168335155587675751009 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((7168294819 : Int)+1) * 19532834816595756267989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7364499661008080516979 rfl
  have hBridge5 : (rdn q11EdgeS000G014082F01AtanRatio) = N3.frac (7168294819) 1099511627776 := root129_rdn_cert (7168294819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7168294819 : Int) * 1099511627776 = (7168294819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082F01AtanRatio) = q11EdgeS000G014082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082F01AtanUp_exact : rup q11EdgeS000G014082F01AtanRatio = q11EdgeS000G014082F01AtanUp := by
  have hBridge1 : q11EdgeS000G014082F01AtanRatio = N3.frac (127344827550000000000) (19532834816595756267989) := rfl
  have hInt2 : 0 < (19532834816595756267989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7168294820 : Int)-1) * 19532834816595756267989 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12168335155587675751008 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (7168294820 : Int) * 19532834816595756267989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7364499661008080516980 rfl
  have hBridge5 : (rup q11EdgeS000G014082F01AtanRatio) = N3.frac (7168294820) 1099511627776 := root129_rup_cert (7168294820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F01AtanUp = N3.frac (1792073705) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7168294820 : Int) * 274877906944 = (1792073705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082F01AtanRatio) = q11EdgeS000G014082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082F01AtanH0 : Rat := ((1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G014082F01AtanH1 : Rat := ((352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G014082F01AtanH2 : Rat := ((174912549054748604468592231226335664290873962830346593819367977015894732699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G014082F01AtanH3 : Rat := ((144683879022943660477145715179757277160491021272175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G014082F01AtanH4 : Rat := ((13297721555705412001583087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G014082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F01AtanP1 : Rat := ((51384450612102242761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G014082F01AtanP2 : Rat := ((2640361764707574550750088493046176903121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G014082F01AtanP3 : Rat := ((135673538696699487002188544505242806182359503587121520557081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G014082F01AtanP4 : Rat := ((6971510248529697274460684098180200319178527581180754917449008079687846219540641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G014082F01AtanP5 : Rat := ((358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G014082F01AtanP6 : Rat := ((18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G014082F01AtanH6_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 6 0 = q11EdgeS000G014082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082F01AtanH5_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 5 1 = q11EdgeS000G014082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51384450612102242761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH6)) = q11EdgeS000G014082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F01AtanDown ^ 2) 5 0 q11EdgeS000G014082F01AtanH6 q11EdgeS000G014082F01AtanH5 q11EdgeS000G014082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc34ce57a6168668 : q11EdgeS000G014082F01AtanH4 = N3.frac (13297721555705412001583087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanH4_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 4 2 = q11EdgeS000G014082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH4 = N3.frac (13297721555705412001583087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc34ce57a6168668
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51384450612102242761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-51384450612102242761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH5) = N3.frac (-51384450612102242761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-51384450612102242761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297721555705412001583087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH5)) = N3.frac (13297721555705412001583087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297721555705412001583087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297721555705412001583087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH5)) = q11EdgeS000G014082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F01AtanDown ^ 2) 4 1 q11EdgeS000G014082F01AtanH5 q11EdgeS000G014082F01AtanH4 q11EdgeS000G014082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f76f51af7d670d0 : q11EdgeS000G014082F01AtanH3 = N3.frac (144683879022943660477145715179757277160491021272175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanH3_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 3 3 = q11EdgeS000G014082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH3 = N3.frac (144683879022943660477145715179757277160491021272175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f76f51af7d670d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F01AtanH4 = N3.frac (13297721555705412001583087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc34ce57a6168668
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51384450612102242761 : Int) * (13297721555705412001583087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-683296116532632145583322736391683635185783207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH4) = N3.frac (-683296116532632145583322736391683635185783207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-683296116532632145583322736391683635185783207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683879022943660477145715179757277160491021272175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH4)) = N3.frac (144683879022943660477145715179757277160491021272175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683879022943660477145715179757277160491021272175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683879022943660477145715179757277160491021272175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH4)) = q11EdgeS000G014082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F01AtanDown ^ 2) 3 2 q11EdgeS000G014082F01AtanH4 q11EdgeS000G014082F01AtanH3 q11EdgeS000G014082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d2d9e04648669f2 : q11EdgeS000G014082F01AtanH2 = N3.frac (174912549054748604468592231226335664290873962830346593819367977015894732699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanH2_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 2 4 = q11EdgeS000G014082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH2 = N3.frac (174912549054748604468592231226335664290873962830346593819367977015894732699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d2d9e04648669f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F01AtanH3 = N3.frac (144683879022943660477145715179757277160491021272175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f76f51af7d670d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51384450612102242761 : Int) * (144683879022943660477145715179757277160491021272175 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-1062071662288832030844269442653755209388592067936606934207382414925025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH3) = N3.frac (-1062071662288832030844269442653755209388592067936606934207382414925025) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-1062071662288832030844269442653755209388592067936606934207382414925025 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174912549054748604468592231226335664290873962830346593819367977015894732699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH3)) = N3.frac (174912549054748604468592231226335664290873962830346593819367977015894732699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174912549054748604468592231226335664290873962830346593819367977015894732699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174912549054748604468592231226335664290873962830346593819367977015894732699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH3)) = q11EdgeS000G014082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F01AtanDown ^ 2) 2 3 q11EdgeS000G014082F01AtanH3 q11EdgeS000G014082F01AtanH2 q11EdgeS000G014082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c3d4abd1606aa4f5 : q11EdgeS000G014082F01AtanH1 = N3.frac (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanH1_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 1 5 = q11EdgeS000G014082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH1 = N3.frac (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3d4abd1606aa4f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F01AtanH2 = N3.frac (174912549054748604468592231226335664290873962830346593819367977015894732699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d2d9e04648669f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-51384450612102242761 : Int) * (174912549054748604468592231226335664290873962830346593819367977015894732699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-8987785238340640492341205448098294942992356119602536346016524274366631748607796580144502741939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH2) = N3.frac (-8987785238340640492341205448098294942992356119602536346016524274366631748607796580144502741939) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-8987785238340640492341205448098294942992356119602536346016524274366631748607796580144502741939 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH2)) = N3.frac (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH2)) = q11EdgeS000G014082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F01AtanDown ^ 2) 1 4 q11EdgeS000G014082F01AtanH2 q11EdgeS000G014082F01AtanH1 q11EdgeS000G014082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60b14e6be78d145d : q11EdgeS000G014082F01AtanH0 = N3.frac (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanH0_exact : hsum (-q11EdgeS000G014082F01AtanDown ^ 2) 0 6 = q11EdgeS000G014082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge8 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (-51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F01AtanH0 = N3.frac (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60b14e6be78d145d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F01AtanH1 = N3.frac (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3d4abd1606aa4f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-51384450612102242761 : Int) * (352428873141711822954686240312528000614503253832728104504915848766391888122057082957208599841793101 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-18109364026229137744797690390340288791541310463153753504472565095719604235095805957709074429113439663957596901836991861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH1) = N3.frac (-18109364026229137744797690390340288791541310463153753504472565095719604235095805957709074429113439663957596901836991861) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-18109364026229137744797690390340288791541310463153753504472565095719604235095805957709074429113439663957596901836991861 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH1)) = N3.frac (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F01AtanDown ^ 2)) * q11EdgeS000G014082F01AtanH1)) = q11EdgeS000G014082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F01AtanDown ^ 2) 0 5 q11EdgeS000G014082F01AtanH1 q11EdgeS000G014082F01AtanH0 q11EdgeS000G014082F01AtanH1_exact hBridge33
theorem q11EdgeS000G014082F01AtanP0_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e0b7ed701757b204 : q11EdgeS000G014082F01AtanP1 = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanP1_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP1 = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0b7ed701757b204
  have hBridge2 : q11EdgeS000G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge10 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51384450612102242761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01AtanP0 * (q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51384450612102242761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (51384450612102242761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F01AtanP0 * (q11EdgeS000G014082F01AtanDown ^ 2)) = q11EdgeS000G014082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01AtanDown ^ 2) 0 q11EdgeS000G014082F01AtanP0 q11EdgeS000G014082F01AtanP1 q11EdgeS000G014082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a2056ac2e761aff : q11EdgeS000G014082F01AtanP2 = N3.frac (2640361764707574550750088493046176903121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanP2_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP2 = N3.frac (2640361764707574550750088493046176903121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a2056ac2e761aff
  have hBridge2 : q11EdgeS000G014082F01AtanP1 = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0b7ed701757b204
  have hBridge3 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge10 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51384450612102242761 : Int) * (51384450612102242761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2640361764707574550750088493046176903121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01AtanP1 * (q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (2640361764707574550750088493046176903121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2640361764707574550750088493046176903121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2640361764707574550750088493046176903121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F01AtanP1 * (q11EdgeS000G014082F01AtanDown ^ 2)) = q11EdgeS000G014082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01AtanDown ^ 2) 1 q11EdgeS000G014082F01AtanP1 q11EdgeS000G014082F01AtanP2 q11EdgeS000G014082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1c01a0d71363d30 : q11EdgeS000G014082F01AtanP3 = N3.frac (135673538696699487002188544505242806182359503587121520557081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanP3_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP3 = N3.frac (135673538696699487002188544505242806182359503587121520557081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1c01a0d71363d30
  have hBridge2 : q11EdgeS000G014082F01AtanP2 = N3.frac (2640361764707574550750088493046176903121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a2056ac2e761aff
  have hBridge3 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge10 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2640361764707574550750088493046176903121 : Int) * (51384450612102242761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (135673538696699487002188544505242806182359503587121520557081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01AtanP2 * (q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (135673538696699487002188544505242806182359503587121520557081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135673538696699487002188544505242806182359503587121520557081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (135673538696699487002188544505242806182359503587121520557081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F01AtanP2 * (q11EdgeS000G014082F01AtanDown ^ 2)) = q11EdgeS000G014082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01AtanDown ^ 2) 2 q11EdgeS000G014082F01AtanP2 q11EdgeS000G014082F01AtanP3 q11EdgeS000G014082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45fa5033310911b9 : q11EdgeS000G014082F01AtanP4 = N3.frac (6971510248529697274460684098180200319178527581180754917449008079687846219540641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanP4_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP4 = N3.frac (6971510248529697274460684098180200319178527581180754917449008079687846219540641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45fa5033310911b9
  have hBridge2 : q11EdgeS000G014082F01AtanP3 = N3.frac (135673538696699487002188544505242806182359503587121520557081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1c01a0d71363d30
  have hBridge3 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge10 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135673538696699487002188544505242806182359503587121520557081 : Int) * (51384450612102242761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6971510248529697274460684098180200319178527581180754917449008079687846219540641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01AtanP3 * (q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (6971510248529697274460684098180200319178527581180754917449008079687846219540641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6971510248529697274460684098180200319178527581180754917449008079687846219540641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6971510248529697274460684098180200319178527581180754917449008079687846219540641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F01AtanP3 * (q11EdgeS000G014082F01AtanDown ^ 2)) = q11EdgeS000G014082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01AtanDown ^ 2) 3 q11EdgeS000G014082F01AtanP3 q11EdgeS000G014082F01AtanP4 q11EdgeS000G014082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bdaf955ad05deeb : q11EdgeS000G014082F01AtanP5 = N3.frac (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanP5_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP5 = N3.frac (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bdaf955ad05deeb
  have hBridge2 : q11EdgeS000G014082F01AtanP4 = N3.frac (6971510248529697274460684098180200319178527581180754917449008079687846219540641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45fa5033310911b9
  have hBridge3 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge10 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6971510248529697274460684098180200319178527581180754917449008079687846219540641 : Int) * (51384450612102242761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01AtanP4 * (q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F01AtanP4 * (q11EdgeS000G014082F01AtanDown ^ 2)) = q11EdgeS000G014082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01AtanDown ^ 2) 4 q11EdgeS000G014082F01AtanP4 q11EdgeS000G014082F01AtanP5 q11EdgeS000G014082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ef4205eb035103d : q11EdgeS000G014082F01AtanP6 = N3.frac (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanP6_exact : (q11EdgeS000G014082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G014082F01AtanP6 = N3.frac (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ef4205eb035103d
  have hBridge2 : q11EdgeS000G014082F01AtanP5 = N3.frac (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bdaf955ad05deeb
  have hBridge3 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7168294819 : Int) * (7168294819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51384450612102242761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F01AtanDown ^ 2) = (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanDown) := pow_two q11EdgeS000G014082F01AtanDown
  have hBridge10 : (q11EdgeS000G014082F01AtanDown ^ 2) = N3.frac (51384450612102242761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358227224057338861670985503418509297505242425662228215612349264721933408107415570206951539287549801 : Int) * (51384450612102242761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F01AtanP5 * (q11EdgeS000G014082F01AtanDown ^ 2)) = N3.frac (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F01AtanP5 * (q11EdgeS000G014082F01AtanDown ^ 2)) = q11EdgeS000G014082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F01AtanDown ^ 2) 5 q11EdgeS000G014082F01AtanP5 q11EdgeS000G014082F01AtanP6 q11EdgeS000G014082F01AtanP5_exact hBridge19
def q11EdgeS000G014082F01AtanSeries : QI := ⟨((143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Rat) / (6435 * 2 ^ 520)), ((143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G014082F01AtanShifted : QI := ⟨((143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Rat) / (6435 * 2 ^ 520)), ((143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G014082F01AtanPositive : QI := ⟨((659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151 : Rat) / (122737884521484375 * 2 ^ 520)), ((659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G014082F01AtanValue : QI := ⟨((1719940632917 : Rat) / 1099511627776), ((1719940632919 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f991657beb9e681e : q11EdgeS000G014082F01AtanSeries.lo = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7adb228bd1d8603b : q11EdgeS000G014082F01AtanSeries.hi = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanSeries_exact : atser q11EdgeS000G014082F01AtanRatio = q11EdgeS000G014082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082F01AtanRatio q11EdgeS000G014082F01AtanDown q11EdgeS000G014082F01AtanUp q11EdgeS000G014082F01AtanH0 q11EdgeS000G014082F01AtanP6 q11EdgeS000G014082F01AtanSeries
    q11EdgeS000G014082F01AtanDown_exact q11EdgeS000G014082F01AtanUp_exact q11EdgeS000G014082F01AtanH0_exact q11EdgeS000G014082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01AtanDown = N3.frac (7168294819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082F01AtanUp = N3.frac (1792073705) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G014082F01AtanH0 = N3.frac (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60b14e6be78d145d
  have hBridge7 : q11EdgeS000G014082F01AtanP6 = N3.frac (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8ef4205eb035103d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7168294819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7168294819 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (7168294819 : Int) * (1278195580288993522741935192451100537504412826140002485097671908922524853294101295535716740799239113121108112529608172229259 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (9162482755854290791795572714080991893840997651256527582572766253691174778266841400049866142522751653728194202584859245091056969909121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanH0) = N3.frac (9162482755854290791795572714080991893840997651256527582572766253691174778266841400049866142522751653728194202584859245091056969909121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7168294819 : Int) * (18407309102484813134134042341306186795781427561608953536579691596575011016569826127161961942070828482744887276579240561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) = N3.frac (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) / (13 : Rat)) = N3.frac (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((9162482755854290791795572714080991893840997651256527582572766253691174778266841400049866142522751653728194202584859245091056969909121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanH0) - ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) / (13 : Rat))) = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((9162482755854290791795572714080991893840997651256527582572766253691174778266841400049866142522751653728194202584859245091056969909121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (131949018471073426015596207766711768500846218246305264940275930252346489614945407779065926963221497943897806363441990156370953459 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (143997905679238711810136869848690791939798896173674590543261055400590420790648537298006881328124690978560689564003150321026468217203857148366977974425388569053 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanH0) + ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) / (13 : Rat))) = N3.frac (143997905679238711810136869848690791939798896173674590543261055400590420790648537298006881328124690978560689564003150321026468217203857148366977974425388569053) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1792073705 : Int) * 1099511627776 - (7168294819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G014082F01AtanUp - q11EdgeS000G014082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((143997905679238711810136869848690791939798896173674590543261055400590420790648537298006881328124690978560689564003150321026468217203857148366977974425388569053 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanH0) + ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F01AtanUp - q11EdgeS000G014082F01AtanDown)) = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082F01AtanSeries.lo = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f991657beb9e681e
  have hBridge52 : q11EdgeS000G014082F01AtanSeries.hi = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7adb228bd1d8603b
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanH0) - ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) / (13 : Rat))) = q11EdgeS000G014082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanH0) + ((q11EdgeS000G014082F01AtanDown * q11EdgeS000G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F01AtanUp - q11EdgeS000G014082F01AtanDown)) = q11EdgeS000G014082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_184b278d19420e64 : q11EdgeS000G014082F01AtanShifted.lo = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5f0540e11381b10 : q11EdgeS000G014082F01AtanShifted.hi = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanShifted_exact : atanS q11EdgeS000G014082F01AtanReduced = q11EdgeS000G014082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082F01AtanReduced q11EdgeS000G014082F01AtanRatio q11EdgeS000G014082F01AtanIndex q11EdgeS000G014082F01AtanSeries q11EdgeS000G014082F01AtanShifted
    q11EdgeS000G014082F01AtanIndex_exact q11EdgeS000G014082F01AtanRatio_exact q11EdgeS000G014082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01AtanSeries.lo = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f991657beb9e681e
  have hBridge5 : q11EdgeS000G014082F01AtanSeries.hi = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7adb228bd1d8603b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082F01AtanSeries.lo) = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082F01AtanSeries.hi) = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082F01AtanShifted.lo = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_184b278d19420e64
  have hBridge17 : q11EdgeS000G014082F01AtanShifted.hi = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5f0540e11381b10
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082F01AtanSeries.lo) = q11EdgeS000G014082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082F01AtanSeries.hi) = q11EdgeS000G014082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a457b953f2066d20 : q11EdgeS000G014082F01AtanPositive.lo = N3.frac (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3359b0d6b0196952 : q11EdgeS000G014082F01AtanPositive.hi = N3.frac (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F01AtanPositive_exact : atanP q11EdgeS000G014082F01AtanMagnitude = q11EdgeS000G014082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082F01AtanMagnitude q11EdgeS000G014082F01AtanReduced q11EdgeS000G014082F01AtanShifted q11EdgeS000G014082F01AtanPositive
    q11EdgeS000G014082F01AtanReduced_exact q11EdgeS000G014082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01AtanMagnitude = N3.frac (19532834816595756267989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (19532834816595756267989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19405489989045756267988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082F01AtanShifted.lo = N3.frac (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_184b278d19420e64
  have hBridge24 : q11EdgeS000G014082F01AtanShifted.hi = N3.frac (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5f0540e11381b10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (143997905699327163731420279857631370113517921351166819591310144756369095825837804437312073093598860751774260398416636622792719835536064871863198090371365851613 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F01AtanShifted.hi) = N3.frac (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (143997905679238711810136869718061263653436204418234344854216404584752664726806325007133710378301666259764735862727882627437185252745028848559407719618144644643 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F01AtanShifted.lo) = N3.frac (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082F01AtanPositive.lo = N3.frac (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a457b953f2066d20
  have hBridge46 : q11EdgeS000G014082F01AtanPositive.hi = N3.frac (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3359b0d6b0196952
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F01AtanShifted.hi) = q11EdgeS000G014082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F01AtanShifted.lo) = q11EdgeS000G014082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082F01AtanValue_exact : atanI q11EdgeS000G014082F01AtanArgument = q11EdgeS000G014082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082F01AtanArgument q11EdgeS000G014082F01AtanMagnitude q11EdgeS000G014082F01AtanPositive q11EdgeS000G014082F01AtanValue
    q11EdgeS000G014082F01AtanMagnitude_exact q11EdgeS000G014082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01AtanArgument = N3.frac (19532834816595756267989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (19532834816595756267989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532834816595756267989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F01AtanPositive.lo = N3.frac (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a457b953f2066d20
  have hBridge10 : q11EdgeS000G014082F01AtanPositive.hi = N3.frac (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3359b0d6b0196952
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1719940632917 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66689512538356141660600926765378456000025612342073496460436174347007136434390143953499479543269763853541480209418119996486802299348831378172179114308199268587535535676850176 rfl
  have hInt13 : (659006971584665162610499282728801348367248927453059252293445645458864698082741090419758473506650594355617295870607462220555594470024893522624833410616961549324846082225656151 : Int) * 1099511627776 < ((1719940632917 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 354595858697877317010096587216333554890256218983668941946063424726965283162891471259977381339074101171777636037798861142399458618106618707791202386444491931412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G014082F01AtanPositive.lo) = N3.frac (1719940632917) 1099511627776 := root129_rdn_cert (1719940632917 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1719940632919 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66689514854396965830938189684264597159819294560907248439620675115264337117256652520813994534235628025192795411658924265430965974756902493635856699852586083696921888300204031 rfl
  have hInt17 : (659006971585048319425679505096982983084233734391958376212358834022453257364522571405968834771417420722624192895807922733642920309874393879813553929734291389304109095686450857 : Int) * 1099511627776 ≤ (1719940632919 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 354595856381836492839759324297447413730462536764835189966878923958708082480024962692662866348108237000126320835558056873455294942698547592327524800900105116303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G014082F01AtanPositive.hi) = N3.frac (1719940632919) 1099511627776 := root129_rup_cert (1719940632919 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082F01AtanValue.lo = N3.frac (1719940632917) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082F01AtanValue.hi = N3.frac (1719940632919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719940632917 : Int) * 1099511627776 = (1719940632917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082F01AtanPositive.lo) = q11EdgeS000G014082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719940632919 : Int) * 1099511627776 = (1719940632919 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082F01AtanPositive.hi) = q11EdgeS000G014082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082F01 : EV := ⟨⟨((400225478215 : Rat) / 274877906944), ((1600901912865 : Rat) / 1099511627776)⟩, ⟨((2996293514661 : Rat) / 2199023255552), ((2996293514663 : Rat) / 2199023255552)⟩, ⟨((1719940632917 : Rat) / 1099511627776), ((1719940632919 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082F01AtU_exact : edge q11EdgeS000G014082F01U q11EdgeS000G014082Y = q11EdgeS000G014082F01 := by
  refine q11Edge082_exact q11EdgeS000G014082F01U q11EdgeS000G014082Y q11EdgeS000G014082F01LogArgument q11EdgeS000G014082F01AtanArgument q11EdgeS000G014082F01LogValue q11EdgeS000G014082F01AtanValue q11EdgeS000G014082F01
    q11EdgeS000G014082F01LogArgument_exact q11EdgeS000G014082F01AtanArgument_exact q11EdgeS000G014082F01LogValue_exact q11EdgeS000G014082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F01U = N3.frac (19532834816595756267989) (5000618474289343805000) := rfl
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
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (19532834816595756267989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532834816595756267989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082F01LogValue.lo = N3.frac (2996293514661) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082F01LogValue.hi = N3.frac (2996293514663) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996293514661 : Int) * (2199023255552 : Int) = (2996293514661 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) = N3.frac (2996293514661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996293514663 : Int) * (2199023255552 : Int) = (2996293514663 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) = N3.frac (2996293514663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082F01AtanValue.lo = N3.frac (1719940632917) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082F01AtanValue.hi = N3.frac (1719940632919) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996293514661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797270259109 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) - (1 : Rat)) = N3.frac (797270259109) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532834816595756267989 : Int) * (797270259109 : Int) * (10996476317105228023692903055360000 : Int) = (15572948275360595093089400872361801 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) - (1 : Rat))) = N3.frac (15572948275360595093089400872361801) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1719940632917 : Int) * (8590997122738459393510080512 : Int) = (342227411398520653848984375 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.lo) = N3.frac (342227411398520653848984375) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15572948275360595093089400872361801 : Int) * 8590997122738459393510080512 + (342227411398520653848984375 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (16010999361950701530016100872361801 : Int) * 10996476317105228023692903055360000 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.lo)) = N3.frac (16010999361950701530016100872361801) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996293514663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797270259111 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) - (1 : Rat)) = N3.frac (797270259111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532834816595756267989 : Int) * (797270259111 : Int) * (10996476317105228023692903055360000 : Int) = (15572948275399660762722592384897779 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) - (1 : Rat))) = N3.frac (15572948275399660762722592384897779) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (505352771925791729030004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1719940632919 : Int) * (505352771925791729030004736 : Int) = (20131024199936388613828125 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.hi) = N3.frac (20131024199936388613828125) (505352771925791729030004736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (505352771925791729030004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15572948275399660762722592384897779 : Int) * 505352771925791729030004736 + (20131024199936388613828125 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (16010999361990276578959492384897779 : Int) * 10996476317105228023692903055360000 * 505352771925791729030004736 := rfl
  have hBridge77 : ((q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.hi)) = N3.frac (16010999361990276578959492384897779) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1600901912860 : Int) * 10996476317105228023692903055360000 ≤ (16010999361950701530016100872361801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5465756896690891126774951183384576 rfl
  have hInt80 : (16010999361950701530016100872361801 : Int) * 1099511627776 < ((1600901912860 : Int)+1) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5530719420414336896917951871975423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.lo))) = N3.frac (1600901912860) 1099511627776 := root129_rdn_cert (1600901912860 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1600901912865 : Int)-1) * 10996476317105228023692903055360000 < (16010999361990276578959492384897779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4993078111333249858499219506069503 rfl
  have hInt84 : (16010999361990276578959492384897779 : Int) * 1099511627776 ≤ (1600901912865 : Int) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6003398205771978165193683549290496 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.hi))) = N3.frac (1600901912865) 1099511627776 := root129_rup_cert (1600901912865 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082F01.g.lo = N3.frac (400225478215) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1600901912860 : Int) * 274877906944 = (400225478215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.lo))) = q11EdgeS000G014082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082F01.g.hi = N3.frac (1600901912865) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1600901912865 : Int) * 1099511627776 = (1600901912865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F01AtanValue.hi))) = q11EdgeS000G014082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082F01.l.lo = N3.frac (2996293514661) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996293514661 : Int) * 2199023255552 = (2996293514661 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.lo) = q11EdgeS000G014082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082F01.l.hi = N3.frac (2996293514663) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996293514663 : Int) * 2199023255552 = (2996293514663 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F01LogValue.hi) = q11EdgeS000G014082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082F01.a.lo = N3.frac (1719940632917) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719940632917 : Int) * 1099511627776 = (1719940632917 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082F01AtanValue.lo = q11EdgeS000G014082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082F01.a.hi = N3.frac (1719940632919) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719940632919 : Int) * 1099511627776 = (1719940632919 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082F01AtanValue.hi = q11EdgeS000G014082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082F01_exact : edge (q11EdgeS000G014082X + frequencyEdge 1) q11EdgeS000G014082Y = q11EdgeS000G014082F01 := by
  rw [q11EdgeS000G014082F01U_exact]
  exact q11EdgeS000G014082F01AtU_exact

end Li2Lean.P0.Q11Data
end
