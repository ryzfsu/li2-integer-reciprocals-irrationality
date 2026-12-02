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
def q11EdgeS000G014082F02U : Rat := ((24533453290885100072989 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082F02LogArgument : Rat := ((601906547081144685935088346506825133127394121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082F02AtanArgument : Rat := ((24533453290885100072989 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082F02U_exact : q11EdgeS000G014082X + frequencyEdge 2 = q11EdgeS000G014082F02U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 2 + (5 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (24533453290885100072989 : Int) * 5000618474289343805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G014082X + frequencyEdge 2) = N3.frac (24533453290885100072989) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082F02U = N3.frac (24533453290885100072989) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24533453290885100072989 : Int) * 5000618474289343805000 = (24533453290885100072989 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X + frequencyEdge 2) = q11EdgeS000G014082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082F02LogArgument_exact : q11EdgeS000G014082F02U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082F02LogArgument := by
  have hBridge1 : q11EdgeS000G014082F02U = N3.frac (24533453290885100072989) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24533453290885100072989 : Int) * (24533453290885100072989 : Int) * (25006185125403884629324626977491878025000000 : Int) = (601890330376040946696085846506825133127394121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082F02U * q11EdgeS000G014082F02U) = N3.frac (601890330376040946696085846506825133127394121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02U ^ 2) = (q11EdgeS000G014082F02U * q11EdgeS000G014082F02U) := pow_two q11EdgeS000G014082F02U
  have hBridge8 : (q11EdgeS000G014082F02U ^ 2) = N3.frac (601890330376040946696085846506825133127394121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601890330376040946696085846506825133127394121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (601906547081144685935088346506825133127394121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082F02U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (601906547081144685935088346506825133127394121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082F02LogArgument = N3.frac (601906547081144685935088346506825133127394121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601906547081144685935088346506825133127394121 : Int) * 25006185125403884629324626977491878025000000 = (601906547081144685935088346506825133127394121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082F02U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082F02AtanArgument_exact : q11EdgeS000G014082F02U / q11EdgeS000G014082Y = q11EdgeS000G014082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G014082F02U = N3.frac (24533453290885100072989) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24533453290885100072989 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (24533453290885100072989 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082F02U / q11EdgeS000G014082Y) = N3.frac (24533453290885100072989) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082F02AtanArgument = N3.frac (24533453290885100072989) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24533453290885100072989 : Int) * 127344827550000000000 = (24533453290885100072989 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082F02U / q11EdgeS000G014082Y) = q11EdgeS000G014082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082F02LogK : Int := 5
def q11EdgeS000G014082F02LogDown : Rat := ((413524721503 : Rat) / 549755813888)
def q11EdgeS000G014082F02LogUp : Rat := ((827049443007 : Rat) / 1099511627776)
def q11EdgeS000G014082F02LogY : Rat := ((-136231092385 : Rat) / 963280535391)
theorem q11EdgeS000G014082F02LogK_exact : logRed q11EdgeS000G014082F02LogArgument = q11EdgeS000G014082F02LogK := by
  have hBridge1 : q11EdgeS000G014082F02LogArgument = N3.frac (601906547081144685935088346506825133127394121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7754395168841743651115330858094375568187719 : Int) * 601906547081144685935088346506825133127394121 + (186650670519054574671691338933567671325744761 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082F02LogArgument.num = (601906547081144685935088346506825133127394121 : Int) ∧ q11EdgeS000G014082F02LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (-7754395168841743651115330858094375568187719) (186650670519054574671691338933567671325744761) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601906547081144685935088346506825133127394121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601906547081144685935088346506825133127394121 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601906547081144685935088346506825133127394121 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (601906547081144685935088346506825133127394121 : Int) * 1 * (400098962006462154069194031639870048400000000 : Int) = (601906547081144685935088346506825133127394121 : Int) * 25006185125403884629324626977491878025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082F02LogArgument / pow2z (4 : Int)) = N3.frac (601906547081144685935088346506825133127394121) (400098962006462154069194031639870048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400098962006462154069194031639870048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400098962006462154069194031639870048399999999 rfl
  have hInt41 : (4 : Int) * 400098962006462154069194031639870048400000000 < (601906547081144685935088346506825133127394121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205323793217585441528488912960995205782182362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G014082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601906547081144685935088346506825133127394121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G014082F02LogDown_exact : rdn (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK) = q11EdgeS000G014082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogArgument = N3.frac (601906547081144685935088346506825133127394121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800197924012924308138388063279740096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601906547081144685935088346506825133127394121 : Int) * 1 * (800197924012924308138388063279740096800000000 : Int) = (601906547081144685935088346506825133127394121 : Int) * 25006185125403884629324626977491878025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK) = N3.frac (601906547081144685935088346506825133127394121) (800197924012924308138388063279740096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800197924012924308138388063279740096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827049443006 : Int) * 800197924012924308138388063279740096800000000 ≤ (601906547081144685935088346506825133127394121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774413798769520039899496995804488577002704896 rfl
  have hInt18 : (601906547081144685935088346506825133127394121 : Int) * 1099511627776 < ((827049443006 : Int)+1) * 800197924012924308138388063279740096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25784125243404268238891067475251519797295103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK)) = N3.frac (827049443006) 1099511627776 := root129_rdn_cert (827049443006 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F02LogDown = N3.frac (413524721503) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827049443006 : Int) * 549755813888 = (413524721503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK)) = q11EdgeS000G014082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F02LogUp_exact : rup (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK) = q11EdgeS000G014082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogArgument = N3.frac (601906547081144685935088346506825133127394121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800197924012924308138388063279740096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601906547081144685935088346506825133127394121 : Int) * 1 * (800197924012924308138388063279740096800000000 : Int) = (601906547081144685935088346506825133127394121 : Int) * 25006185125403884629324626977491878025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK) = N3.frac (601906547081144685935088346506825133127394121) (800197924012924308138388063279740096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800197924012924308138388063279740096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827049443007 : Int)-1) * 800197924012924308138388063279740096800000000 < (601906547081144685935088346506825133127394121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774413798769520039899496995804488577002704895 rfl
  have hInt18 : (601906547081144685935088346506825133127394121 : Int) * 1099511627776 ≤ (827049443007 : Int) * 800197924012924308138388063279740096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25784125243404268238891067475251519797295104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK)) = N3.frac (827049443007) 1099511627776 := root129_rup_cert (827049443007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082F02LogUp = N3.frac (827049443007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827049443007 : Int) * 1099511627776 = (827049443007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082F02LogArgument / pow2z q11EdgeS000G014082F02LogK)) = q11EdgeS000G014082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082F02LogY_exact : logCoordinate q11EdgeS000G014082F02LogDown = q11EdgeS000G014082F02LogY := by
  have hBridge1 : q11EdgeS000G014082F02LogDown = N3.frac (413524721503) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413524721503 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136231092385 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082F02LogDown - (1 : Rat)) = N3.frac (-136231092385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413524721503 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963280535391 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082F02LogDown + (1 : Rat)) = N3.frac (963280535391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136231092385 : Int) * 549755813888 * (963280535391 : Int) = (-136231092385 : Int) * 549755813888 * (963280535391 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082F02LogDown - (1 : Rat)) / (q11EdgeS000G014082F02LogDown + (1 : Rat))) = N3.frac (-136231092385) (963280535391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082F02LogDown = ((q11EdgeS000G014082F02LogDown - (1 : Rat)) / (q11EdgeS000G014082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082F02LogDown = N3.frac (-136231092385) (963280535391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt23 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136231092385 : Int) * 963280535391 = (-136231092385 : Int) * 963280535391 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082F02LogDown = q11EdgeS000G014082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082F02LogH0 : Rat := ((53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652 : Rat) / 52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877)
def q11EdgeS000G014082F02LogH1 : Rat := ((19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279 : Rat) / 57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917)
def q11EdgeS000G014082F02LogH2 : Rat := ((62411509271063806279737343136107533786486744296078781237207727287072705632 : Rat) / 307593701359645067364567905304583332754899043202112978832286566690975678785)
def q11EdgeS000G014082F02LogH3 : Rat := ((9620920339862657174318093114585106634226613926071 : Rat) / 66298219356310741199338302178251334680081571592397)
def q11EdgeS000G014082F02LogH4 : Rat := ((1152670387031842364849524 : Rat) / 10207003288494887638751691)
def q11EdgeS000G014082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F02LogP1 : Rat := ((18558910532410404988225 : Rat) / 927909389863171603522881)
def q11EdgeS000G014082F02LogP2 : Rat := ((344433160150013861940877009225759962388650625 : Rat) / 861015835796243392199198729587679671169890540161)
def q11EdgeS000G014082F02LogP3 : Rat := ((6392304203619492049356202266080050136296123195311673102626763890625 : Rat) / 798944678856220954193682870920995669493244268057436308655289783612923841)
def q11EdgeS000G014082F02LogP4 : Rat := ((118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625 : Rat) / 741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921)
def q11EdgeS000G014082F02LogP5 : Rat := ((2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625 : Rat) / 687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401)
def q11EdgeS000G014082F02LogP6 : Rat := ((40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625 : Rat) / 638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281)
theorem q11EdgeS000G014082F02LogH6_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 6 0 = q11EdgeS000G014082F02LogH6 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082F02LogH5_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 5 1 = q11EdgeS000G014082F02LogH5 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18558910532410404988225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927909389863171603522881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH6)) = q11EdgeS000G014082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 5 0 q11EdgeS000G014082F02LogH6 q11EdgeS000G014082F02LogH5 q11EdgeS000G014082F02LogH6_exact hBridge32
theorem q11EdgeS000G014082F02LogH4_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 4 2 = q11EdgeS000G014082F02LogH4 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH4 = N3.frac (1152670387031842364849524) (10207003288494887638751691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10207003288494887638751691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18558910532410404988225 : Int) * (1 : Int) * (10207003288494887638751691 : Int) = (18558910532410404988225 : Int) * 927909389863171603522881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH5) = N3.frac (18558910532410404988225) (10207003288494887638751691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10207003288494887638751691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10207003288494887638751691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10207003288494887638751691 + (18558910532410404988225 : Int) * 9) * (10207003288494887638751691 : Int) = (1152670387031842364849524 : Int) * 9 * 10207003288494887638751691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH5)) = N3.frac (1152670387031842364849524) (10207003288494887638751691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10207003288494887638751691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10207003288494887638751691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1152670387031842364849524 : Int) * 10207003288494887638751691 = (1152670387031842364849524 : Int) * 10207003288494887638751691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH5)) = q11EdgeS000G014082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 4 1 q11EdgeS000G014082F02LogH5 q11EdgeS000G014082F02LogH4 q11EdgeS000G014082F02LogH5_exact hBridge32
theorem q11EdgeS000G014082F02LogH3_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 3 3 = q11EdgeS000G014082F02LogH3 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH3 = N3.frac (9620920339862657174318093114585106634226613926071) (66298219356310741199338302178251334680081571592397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F02LogH4 = N3.frac (1152670387031842364849524) (10207003288494887638751691) := rfl
  have hInt19 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10207003288494887638751691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9471174193758677314191186025464476382868795941771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18558910532410404988225 : Int) * (1152670387031842364849524 : Int) * (9471174193758677314191186025464476382868795941771 : Int) = (21392306586282837160986727017232893051116854900 : Int) * 927909389863171603522881 * 10207003288494887638751691 := rfl
  have hBridge23 : ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH4) = N3.frac (21392306586282837160986727017232893051116854900) (9471174193758677314191186025464476382868795941771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9471174193758677314191186025464476382868795941771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66298219356310741199338302178251334680081571592397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9471174193758677314191186025464476382868795941771 + (21392306586282837160986727017232893051116854900 : Int) * 7) * (66298219356310741199338302178251334680081571592397 : Int) = (9620920339862657174318093114585106634226613926071 : Int) * 7 * 9471174193758677314191186025464476382868795941771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH4)) = N3.frac (9620920339862657174318093114585106634226613926071) (66298219356310741199338302178251334680081571592397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66298219356310741199338302178251334680081571592397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66298219356310741199338302178251334680081571592397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9620920339862657174318093114585106634226613926071 : Int) * 66298219356310741199338302178251334680081571592397 = (9620920339862657174318093114585106634226613926071 : Int) * 66298219356310741199338302178251334680081571592397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH4)) = q11EdgeS000G014082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 3 2 q11EdgeS000G014082F02LogH4 q11EdgeS000G014082F02LogH3 q11EdgeS000G014082F02LogH4_exact hBridge32
theorem q11EdgeS000G014082F02LogH2_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 2 4 = q11EdgeS000G014082F02LogH2 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH2 = N3.frac (62411509271063806279737343136107533786486744296078781237207727287072705632) (307593701359645067364567905304583332754899043202112978832286566690975678785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F02LogH3 = N3.frac (9620920339862657174318093114585106634226613926071) (66298219356310741199338302178251334680081571592397) := rfl
  have hInt19 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66298219356310741199338302178251334680081571592397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61518740271929013472913581060916666550979808640422595766457313338195135757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18558910532410404988225 : Int) * (9620920339862657174318093114585106634226613926071 : Int) * (61518740271929013472913581060916666550979808640422595766457313338195135757 : Int) = (178553799826958561364752415038173447101387131131237094150082789775513975 : Int) * 927909389863171603522881 * 66298219356310741199338302178251334680081571592397 := rfl
  have hBridge23 : ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH3) = N3.frac (178553799826958561364752415038173447101387131131237094150082789775513975) (61518740271929013472913581060916666550979808640422595766457313338195135757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61518740271929013472913581060916666550979808640422595766457313338195135757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307593701359645067364567905304583332754899043202112978832286566690975678785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61518740271929013472913581060916666550979808640422595766457313338195135757 + (178553799826958561364752415038173447101387131131237094150082789775513975 : Int) * 5) * (307593701359645067364567905304583332754899043202112978832286566690975678785 : Int) = (62411509271063806279737343136107533786486744296078781237207727287072705632 : Int) * 5 * 61518740271929013472913581060916666550979808640422595766457313338195135757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH3)) = N3.frac (62411509271063806279737343136107533786486744296078781237207727287072705632) (307593701359645067364567905304583332754899043202112978832286566690975678785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307593701359645067364567905304583332754899043202112978832286566690975678785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307593701359645067364567905304583332754899043202112978832286566690975678785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62411509271063806279737343136107533786486744296078781237207727287072705632 : Int) * 307593701359645067364567905304583332754899043202112978832286566690975678785 = (62411509271063806279737343136107533786486744296078781237207727287072705632 : Int) * 307593701359645067364567905304583332754899043202112978832286566690975678785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH3)) = q11EdgeS000G014082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 2 3 q11EdgeS000G014082F02LogH3 q11EdgeS000G014082F02LogH2 q11EdgeS000G014082F02LogH3_exact hBridge32
theorem q11EdgeS000G014082F02LogH1_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 1 5 = q11EdgeS000G014082F02LogH1 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH1 = N3.frac (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279) (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F02LogH2 = N3.frac (62411509271063806279737343136107533786486744296078781237207727287072705632) (307593701359645067364567905304583332754899043202112978832286566690975678785) := rfl
  have hInt19 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307593701359645067364567905304583332754899043202112978832286566690975678785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18558910532410404988225 : Int) * (62411509271063806279737343136107533786486744296078781237207727287072705632 : Int) * (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) = (231657923350875142387304107094372660728088334994172860272377855669433202450518120234723970236640 : Int) * 927909389863171603522881 * 307593701359645067364567905304583332754899043202112978832286566690975678785 := rfl
  have hBridge23 : ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH2) = N3.frac (231657923350875142387304107094372660728088334994172860272377855669433202450518120234723970236640) (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 + (231657923350875142387304107094372660728088334994172860272377855669433202450518120234723970236640 : Int) * 3) * (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) = (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279 : Int) * 3 * 57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH2)) = N3.frac (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279) (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279 : Int) * 57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 = (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279 : Int) * 57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH2)) = q11EdgeS000G014082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 1 4 q11EdgeS000G014082F02LogH2 q11EdgeS000G014082F02LogH1 q11EdgeS000G014082F02LogH2_exact hBridge32
theorem q11EdgeS000G014082F02LogH0_exact : hsum (q11EdgeS000G014082F02LogY ^ 2) 0 6 = q11EdgeS000G014082F02LogH0 := by
  have hBridge1 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt2 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge6 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge8 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082F02LogH0 = N3.frac (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652) (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082F02LogH1 = N3.frac (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279) (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917) := rfl
  have hInt19 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18558910532410404988225 : Int) * (19259596840309733285804841422356733719991027495597620095964740596033759490855206582488430387155279 : Int) * (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) = (357437134649602465834500000864479872200651326687650633319571267463201329176718065676327170532991051716737622469241589775 : Int) * 927909389863171603522881 * 57083816750876574430252611945787083177788817481810341707077088221092978865214065386761119250755917 := rfl
  have hBridge23 : ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH1) = N3.frac (357437134649602465834500000864479872200651326687650633319571267463201329176718065676327170532991051716737622469241589775) (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 + (357437134649602465834500000864479872200651326687650633319571267463201329176718065676327170532991051716737622469241589775 : Int) * 1) * (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) = (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652 : Int) * 1 * 52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH1)) = N3.frac (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652) (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652 : Int) * 52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 = (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652 : Int) * 52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082F02LogY ^ 2) * q11EdgeS000G014082F02LogH1)) = q11EdgeS000G014082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 0 5 q11EdgeS000G014082F02LogH1 q11EdgeS000G014082F02LogH0 q11EdgeS000G014082F02LogH1_exact hBridge32
theorem q11EdgeS000G014082F02LogP0_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F02LogP0 := by
  have hBridge1 : q11EdgeS000G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082F02LogP1_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F02LogP1 := by
  have hBridge1 : q11EdgeS000G014082F02LogP1 = N3.frac (18558910532410404988225) (927909389863171603522881) := rfl
  have hBridge2 : q11EdgeS000G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt4 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge8 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge10 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18558910532410404988225 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 1 * 927909389863171603522881 := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogP0 * (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18558910532410404988225 : Int) * 927909389863171603522881 = (18558910532410404988225 : Int) * 927909389863171603522881 := rfl
  have hBridge19 : (q11EdgeS000G014082F02LogP0 * (q11EdgeS000G014082F02LogY ^ 2)) = q11EdgeS000G014082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 0 q11EdgeS000G014082F02LogP0 q11EdgeS000G014082F02LogP1 q11EdgeS000G014082F02LogP0_exact hBridge19
theorem q11EdgeS000G014082F02LogP2_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F02LogP2 := by
  have hBridge1 : q11EdgeS000G014082F02LogP2 = N3.frac (344433160150013861940877009225759962388650625) (861015835796243392199198729587679671169890540161) := rfl
  have hBridge2 : q11EdgeS000G014082F02LogP1 = N3.frac (18558910532410404988225) (927909389863171603522881) := rfl
  have hBridge3 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt4 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge8 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge10 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge9.trans hBridge8
  have hInt11 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861015835796243392199198729587679671169890540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18558910532410404988225 : Int) * (18558910532410404988225 : Int) * (861015835796243392199198729587679671169890540161 : Int) = (344433160150013861940877009225759962388650625 : Int) * 927909389863171603522881 * 927909389863171603522881 := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogP1 * (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (344433160150013861940877009225759962388650625) (861015835796243392199198729587679671169890540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861015835796243392199198729587679671169890540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861015835796243392199198729587679671169890540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344433160150013861940877009225759962388650625 : Int) * 861015835796243392199198729587679671169890540161 = (344433160150013861940877009225759962388650625 : Int) * 861015835796243392199198729587679671169890540161 := rfl
  have hBridge19 : (q11EdgeS000G014082F02LogP1 * (q11EdgeS000G014082F02LogY ^ 2)) = q11EdgeS000G014082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 1 q11EdgeS000G014082F02LogP1 q11EdgeS000G014082F02LogP2 q11EdgeS000G014082F02LogP1_exact hBridge19
theorem q11EdgeS000G014082F02LogP3_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F02LogP3 := by
  have hBridge1 : q11EdgeS000G014082F02LogP3 = N3.frac (6392304203619492049356202266080050136296123195311673102626763890625) (798944678856220954193682870920995669493244268057436308655289783612923841) := rfl
  have hBridge2 : q11EdgeS000G014082F02LogP2 = N3.frac (344433160150013861940877009225759962388650625) (861015835796243392199198729587679671169890540161) := rfl
  have hBridge3 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt4 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge8 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge10 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge9.trans hBridge8
  have hInt11 : (861015835796243392199198729587679671169890540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798944678856220954193682870920995669493244268057436308655289783612923841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344433160150013861940877009225759962388650625 : Int) * (18558910532410404988225 : Int) * (798944678856220954193682870920995669493244268057436308655289783612923841 : Int) = (6392304203619492049356202266080050136296123195311673102626763890625 : Int) * 861015835796243392199198729587679671169890540161 * 927909389863171603522881 := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogP2 * (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (6392304203619492049356202266080050136296123195311673102626763890625) (798944678856220954193682870920995669493244268057436308655289783612923841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798944678856220954193682870920995669493244268057436308655289783612923841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798944678856220954193682870920995669493244268057436308655289783612923841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6392304203619492049356202266080050136296123195311673102626763890625 : Int) * 798944678856220954193682870920995669493244268057436308655289783612923841 = (6392304203619492049356202266080050136296123195311673102626763890625 : Int) * 798944678856220954193682870920995669493244268057436308655289783612923841 := rfl
  have hBridge19 : (q11EdgeS000G014082F02LogP2 * (q11EdgeS000G014082F02LogY ^ 2)) = q11EdgeS000G014082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 2 q11EdgeS000G014082F02LogP2 q11EdgeS000G014082F02LogP3 q11EdgeS000G014082F02LogP2_exact hBridge19
theorem q11EdgeS000G014082F02LogP4_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F02LogP4 := by
  have hBridge1 : q11EdgeS000G014082F02LogP4 = N3.frac (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625) (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921) := rfl
  have hBridge2 : q11EdgeS000G014082F02LogP3 = N3.frac (6392304203619492049356202266080050136296123195311673102626763890625) (798944678856220954193682870920995669493244268057436308655289783612923841) := rfl
  have hBridge3 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt4 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge8 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge10 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge9.trans hBridge8
  have hInt11 : (798944678856220954193682870920995669493244268057436308655289783612923841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6392304203619492049356202266080050136296123195311673102626763890625 : Int) * (18558910532410404988225 : Int) * (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 : Int) = (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625 : Int) * 798944678856220954193682870920995669493244268057436308655289783612923841 * 927909389863171603522881 := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogP3 * (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625) (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625 : Int) * 741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 = (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625 : Int) * 741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 := rfl
  have hBridge19 : (q11EdgeS000G014082F02LogP3 * (q11EdgeS000G014082F02LogY ^ 2)) = q11EdgeS000G014082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 3 q11EdgeS000G014082F02LogP3 q11EdgeS000G014082F02LogP4 q11EdgeS000G014082F02LogP3_exact hBridge19
theorem q11EdgeS000G014082F02LogP5_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F02LogP5 := by
  have hBridge1 : q11EdgeS000G014082F02LogP5 = N3.frac (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625) (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401) := rfl
  have hBridge2 : q11EdgeS000G014082F02LogP4 = N3.frac (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625) (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921) := rfl
  have hBridge3 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt4 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge8 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge10 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge9.trans hBridge8
  have hInt11 : (741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118634201810925097046704161692371822139435457533333323051966001809686194813601808312890625 : Int) * (18558910532410404988225 : Int) * (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 : Int) = (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625 : Int) * 741348269491903564029254700594637443867387240023510931260741405468739985262520329698196353905921 * 927909389863171603522881 := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogP4 * (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625) (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625 : Int) * 687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 = (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625 : Int) * 687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 := rfl
  have hBridge19 : (q11EdgeS000G014082F02LogP4 * (q11EdgeS000G014082F02LogY ^ 2)) = q11EdgeS000G014082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 4 q11EdgeS000G014082F02LogP4 q11EdgeS000G014082F02LogP5 q11EdgeS000G014082F02LogP4_exact hBridge19
theorem q11EdgeS000G014082F02LogP6_exact : (q11EdgeS000G014082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F02LogP6 := by
  have hBridge1 : q11EdgeS000G014082F02LogP6 = N3.frac (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625) (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281) := rfl
  have hBridge2 : q11EdgeS000G014082F02LogP5 = N3.frac (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625) (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401) := rfl
  have hBridge3 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hInt4 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge8 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge10 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge9.trans hBridge8
  have hInt11 : (687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2201721537492879324440494950450599957718015839087075353512805364283858408576962968625772277887053084068837890625 : Int) * (18558910532410404988225 : Int) * (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 : Int) = (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625 : Int) * 687904020420350351091547426738888913486248073645072158540638552910590167500287230032478214194603464114920748488044878401 * 927909389863171603522881 := rfl
  have hBridge15 : (q11EdgeS000G014082F02LogP5 * (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625) (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625 : Int) * 638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 = (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625 : Int) * 638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 := rfl
  have hBridge19 : (q11EdgeS000G014082F02LogP5 * (q11EdgeS000G014082F02LogY ^ 2)) = q11EdgeS000G014082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02LogY ^ 2) 5 q11EdgeS000G014082F02LogP5 q11EdgeS000G014082F02LogP6 q11EdgeS000G014082F02LogP5_exact hBridge19
def q11EdgeS000G014082F02LogPositive : QI := ⟨((218595212151 : Rat) / 68719476736), ((3497523394459 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082F02LogPositive_exact : logPos q11EdgeS000G014082F02LogArgument q11EdgeS000G014082F02LogK = q11EdgeS000G014082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082F02LogArgument q11EdgeS000G014082F02LogK q11EdgeS000G014082F02LogDown q11EdgeS000G014082F02LogUp q11EdgeS000G014082F02LogY q11EdgeS000G014082F02LogH0 q11EdgeS000G014082F02LogP6 q11EdgeS000G014082F02LogPositive
    q11EdgeS000G014082F02LogDown_exact q11EdgeS000G014082F02LogUp_exact q11EdgeS000G014082F02LogY_exact q11EdgeS000G014082F02LogH0_exact q11EdgeS000G014082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02LogDown = N3.frac (413524721503) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082F02LogUp = N3.frac (827049443007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082F02LogY = N3.frac (-136231092385) (963280535391) := rfl
  have hBridge7 : q11EdgeS000G014082F02LogH0 = N3.frac (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652) (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877) := rfl
  have hBridge8 : q11EdgeS000G014082F02LogP6 = N3.frac (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625) (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413524721503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413524721502 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963280535391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963280535390 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136231092385 : Int) * 1 < (0 : Int) * 963280535391 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136231092384 rfl
  have hBridge16 : q11EdgeS000G014082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082F02LogY) = N3.frac (136231092385) (963280535391) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136231092385) (963280535391))
  have hInt18 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136231092385 : Int) * (53326046707016579499883651859758926210641752997358206840948739841578644226698834778177149663517457788565635256048697226652 : Int) * (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) = (-7264665595470400669575346873257995340430334622721456537087226778407430545890455844237702257706618456054422853202983201942921896245020 : Int) * 963280535391 * 52968609572366977034049151858894446338441101670670556207629168574115442897522116712500822492984466736848897633579455636877 := rfl
  have hBridge22 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0) = N3.frac (-7264665595470400669575346873257995340430334622721456537087226778407430545890455844237702257706618456054422853202983201942921896245020) (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7264665595470400669575346873257995340430334622721456537087226778407430545890455844237702257706618456054422853202983201942921896245020 : Int) * (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) = (-14529331190940801339150693746515990680860669245442913074174453556814861091780911688475404515413236912108845706405966403885843792490040 : Int) * 1 * 51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) = N3.frac (-14529331190940801339150693746515990680860669245442913074174453556814861091780911688475404515413236912108845706405966403885843792490040) (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614874102952166748610051906318932458478010908171413438898132716012428619170161498249742127338250704328416780704828538242737199078126824785372405713766907871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136231092385 : Int) * (40861553031611428471033240778378804985864489276267387831697321327281907054451390916732426420856781304506004390168197912091386962890625 : Int) * (614874102952166748610051906318932458478010908171413438898132716012428619170161498249742127338250704328416780704828538242737199078126824785372405713766907871 : Int) = (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * 963280535391 * 638312599872670033823363744284521678269729525851935951648836918434911989643921238685643038569407276819705004698681969531910606904508640866193281 := rfl
  have hBridge32 : ((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) = N3.frac (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625) (614874102952166748610051906318932458478010908171413438898132716012428619170161498249742127338250704328416780704828538242737199078126824785372405713766907871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963280535391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136231092385 : Int) * (-136231092385 : Int) * (927909389863171603522881 : Int) = (18558910532410404988225 : Int) * 963280535391 * 963280535391 := rfl
  have hBridge37 : (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) = N3.frac (18558910532410404988225) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082F02LogY ^ 2) = (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogY) := pow_two q11EdgeS000G014082F02LogY
  have hBridge39 : (q11EdgeS000G014082F02LogY ^ 2) = N3.frac (18558910532410404988225) (927909389863171603522881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927909389863171603522881 - (18558910532410404988225 : Int) * 1) * (927909389863171603522881 : Int) = (909350479330761198534656 : Int) * 1 * 927909389863171603522881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2)) = N3.frac (909350479330761198534656) (927909389863171603522881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (614874102952166748610051906318932458478010908171413438898132716012428619170161498249742127338250704328416780704828538242737199078126824785372405713766907871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927909389863171603522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (602576141976614946680119750730845049140207562219381097953101998092944242316826162456513340722676241275659591505011646207607256137667062225211018878591696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909350479330761198534656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * 927909389863171603522881 * (602576141976614946680119750730845049140207562219381097953101998092944242316826162456513340722676241275659591505011646207607256137667062225211018878591696896 : Int) = (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * 614874102952166748610051906318932458478010908171413438898132716012428619170161498249742127338250704328416780704828538242737199078126824785372405713766907871 * (909350479330761198534656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))) = N3.frac (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625) (602576141976614946680119750730845049140207562219381097953101998092944242316826162456513340722676241275659591505011646207607256137667062225211018878591696896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (602576141976614946680119750730845049140207562219381097953101998092944242316826162456513340722676241275659591505011646207607256137667062225211018878591696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * (301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 : Int) = (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * 1 * 602576141976614946680119750730845049140207562219381097953101998092944242316826162456513340722676241275659591505011646207607256137667062225211018878591696896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2)))) = N3.frac (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625) (301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G014082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G014082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827049443007 : Int) * 549755813888 - (413524721503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G014082F02LogUp - q11EdgeS000G014082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827049443006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413524721503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (827049443006 : Int) = (1 : Int) * 1099511627776 * (413524721503 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082F02LogUp - q11EdgeS000G014082F02LogDown) / q11EdgeS000G014082F02LogDown) = N3.frac (1) (827049443006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23199181466099675447184610403137534391897991145446172271194426926578353329197807254575763617823035289112894272942948378992879361300181895670624226825780330496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14529331190940801339150693746515990680860669245442913074174453556814861091780911688475404515413236912108845706405966403885843792490040 : Int) * 301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 - (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * 51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907) * (23199181466099675447184610403137534391897991145446172271194426926578353329197807254575763617823035289112894272942948378992879361300181895670624226825780330496 : Int) = (-6606127141847327856976923120393231228365104181576573554705122779358108311289583950549922476587788916873430202964128681446525013430341809339643338271692491245 : Int) * 51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 * 301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) = N3.frac (-6606127141847327856976923120393231228365104181576573554705122779358108311289583950549922476587788916873430202964128681446525013430341809339643338271692491245) (23199181466099675447184610403137534391897991145446172271194426926578353329197807254575763617823035289112894272942948378992879361300181895670624226825780330496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23199181466099675447184610403137534391897991145446172271194426926578353329197807254575763617823035289112894272942948378992879361300181895670624226825780330496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2212446352586715264051877060235742034139441599411599375838701908738932927055149770219398843557647255812920977873129690074241577272432508055746481592729600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6606127141847327856976923120393231228365104181576573554705122779358108311289583950549922476587788916873430202964128681446525013430341809339643338271692491245 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 23199181466099675447184610403137534391897991145446172271194426926578353329197807254575763617823035289112894272942948378992879361300181895670624226825780330496) * (2212446352586715264051877060235742034139441599411599375838701908738932927055149770219398843557647255812920977873129690074241577272432508055746481592729600000000000000000000 : Int) = (7037745378568679288860407581659251872982754886862501635775170747239341744655641253754981229917731339628873900055007395078004383059873709395505147456789390822061710449245091 : Int) * 23199181466099675447184610403137534391897991145446172271194426926578353329197807254575763617823035289112894272942948378992879361300181895670624226825780330496 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogK : Rat) * L2.lo)) = N3.frac (7037745378568679288860407581659251872982754886862501635775170747239341744655641253754981229917731339628873900055007395078004383059873709395505147456789390822061710449245091) (2212446352586715264051877060235742034139441599411599375838701908738932927055149770219398843557647255812920977873129690074241577272432508055746481592729600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14529331190940801339150693746515990680860669245442913074174453556814861091780911688475404515413236912108845706405966403885843792490040 : Int) * 301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 + (5566614006044033337459148720885272292555203857686024299662582613093972300873950661469125026064955064747898300864219355451085845904337301025390625 : Int) * 51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907) * (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 : Int) = (-2202042380330023100015380662141507441782924082841024053540491679070023529624370738738444691573847887619809040997650781037811744230291529690125131304594111665 : Int) * 51023630587786509196487068239245305154250064001643397945664784062862115898566192934081381113569932459718436820742570965629209443213907 * 301288070988307473340059875365422524570103781109690548976550999046472121158413081228256670361338120637829795752505823103803628068833531112605509439295848448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) = N3.frac (-2202042380330023100015380662141507441782924082841024053540491679070023529624370738738444691573847887619809040997650781037811744230291529690125131304594111665) (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827049443006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2202042380330023100015380662141507441782924082841024053540491679070023529624370738738444691573847887619809040997650781037811744230291529690125131304594111665 : Int) * 827049443006 + (1 : Int) * 7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832) * (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 : Int) = (-2202042380320672920828277587409607060079479650228371498434658493600969926103137894111598677624275372817236457670784881367909597809711834986298439050838998193 : Int) * 7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 * 827049443006 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogUp - q11EdgeS000G014082F02LogDown) / q11EdgeS000G014082F02LogDown)) = N3.frac (-2202042380320672920828277587409607060079479650228371498434658493600969926103137894111598677624275372817236457670784881367909597809711834986298439050838998193) (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (737482117528905088017292353411914011379813866470533125279567302912977642351716590073132947852549085270973659291043230024747192424144169351915493864243200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2202042380320672920828277587409607060079479650228371498434658493600969926103137894111598677624275372817236457670784881367909597809711834986298439050838998193 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832) * (737482117528905088017292353411914011379813866470533125279567302912977642351716590073132947852549085270973659291043230024747192424144169351915493864243200000000000000000000 : Int) = (2345915126217702981140422619786396832307505294970655183274157577160353008485682145303785012301861521610306435721133027292934924159998016144648376239845922115665910151621663 : Int) * 7733060488699891815728203467712511463965997048482057423731475642192784443065935751525254539274345096370964757647649459664293120433393965223541408941926776832 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogUp - q11EdgeS000G014082F02LogDown) / q11EdgeS000G014082F02LogDown)) + ((q11EdgeS000G014082F02LogK : Rat) * L2.hi)) = N3.frac (2345915126217702981140422619786396832307505294970655183274157577160353008485682145303785012301861521610306435721133027292934924159998016144648376239845922115665910151621663) (737482117528905088017292353411914011379813866470533125279567302912977642351716590073132947852549085270973659291043230024747192424144169351915493864243200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2212446352586715264051877060235742034139441599411599375838701908738932927055149770219398843557647255812920977873129690074241577272432508055746481592729600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497523394416 : Int) * 2212446352586715264051877060235742034139441599411599375838701908738932927055149770219398843557647255812920977873129690074241577272432508055746481592729600000000000000000000 ≤ (7037745378568679288860407581659251872982754886862501635775170747239341744655641253754981229917731339628873900055007395078004383059873709395505147456789390822061710449245091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683177591004046516939893423733283790154733739737027105695954925393916326222612004483912074817371576520135076082665323148477530040350803048717066734592428372258235787247616 rfl
  have hInt115 : (7037745378568679288860407581659251872982754886862501635775170747239341744655641253754981229917731339628873900055007395078004383059873709395505147456789390822061710449245091 : Int) * 1099511627776 < ((3497523394416 : Int)+1) * 2212446352586715264051877060235742034139441599411599375838701908738932927055149770219398843557647255812920977873129690074241577272432508055746481592729600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529268761582668747111983636502458243984707859674572270142746983345016600832537765735486768740275679292785901790464366925764047232081705007029414858137171627741764212752383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogK : Rat) * L2.lo))) = N3.frac (3497523394416) 1099511627776 := root129_rdn_cert (3497523394416 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (737482117528905088017292353411914011379813866470533125279567302912977642351716590073132947852549085270973659291043230024747192424144169351915493864243200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497523394459 : Int)-1) * 737482117528905088017292353411914011379813866470533125279567302912977642351716590073132947852549085270973659291043230024747192424144169351915493864243200000000000000000000 < (2345915126217702981140422619786396832307505294970655183274157577160353008485682145303785012301861521610306435721133027292934924159998016144648376239845922115665910151621663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197272567046290606506655532377418496687538554257003425038581072633406336927558650004567915689546295596599609715209457000511328852775966196923721587357021002097651234111487 rfl
  have hInt119 : (2345915126217702981140422619786396832307505294970655183274157577160353008485682145303785012301861521610306435721133027292934924159998016144648376239845922115665910151621663 : Int) * 1099511627776 ≤ (3497523394459 : Int) * 737482117528905088017292353411914011379813866470533125279567302912977642351716590073132947852549085270973659291043230024747192424144169351915493864243200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540209550482614481510636821034495514692275312213529700240986230279571305424157940068565032163002789674374049575833773024235863571368203154991772276886178997902348765888512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogUp - q11EdgeS000G014082F02LogDown) / q11EdgeS000G014082F02LogDown)) + ((q11EdgeS000G014082F02LogK : Rat) * L2.hi))) = N3.frac (3497523394459) 1099511627776 := root129_rup_cert (3497523394459 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082F02LogPositive.lo = N3.frac (218595212151) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G014082F02LogPositive.hi = N3.frac (3497523394459) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497523394416 : Int) * 68719476736 = (218595212151 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogK : Rat) * L2.lo))) = q11EdgeS000G014082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497523394459 : Int) * 1099511627776 = (3497523394459 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082F02LogY * q11EdgeS000G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082F02LogY) * q11EdgeS000G014082F02LogP6) / ((1 : Rat) - (q11EdgeS000G014082F02LogY ^ 2))))) + ((q11EdgeS000G014082F02LogUp - q11EdgeS000G014082F02LogDown) / q11EdgeS000G014082F02LogDown)) + ((q11EdgeS000G014082F02LogK : Rat) * L2.hi))) = q11EdgeS000G014082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082F02LogValue : QI := ⟨((218595212151 : Rat) / 68719476736), ((3497523394459 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082F02LogValue_exact : logI q11EdgeS000G014082F02LogArgument = q11EdgeS000G014082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082F02LogArgument q11EdgeS000G014082F02LogK q11EdgeS000G014082F02LogPositive q11EdgeS000G014082F02LogValue q11EdgeS000G014082F02LogK_exact q11EdgeS000G014082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02LogArgument = N3.frac (601906547081144685935088346506825133127394121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (601906547081144685935088346506825133127394121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601906547081144685935088346506825133127394120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F02LogPositive.lo = N3.frac (218595212151) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G014082F02LogPositive.hi = N3.frac (3497523394459) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082F02LogValue.lo = N3.frac (218595212151) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G014082F02LogValue.hi = N3.frac (3497523394459) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218595212151 : Int) * 68719476736 = (218595212151 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G014082F02LogPositive.lo = q11EdgeS000G014082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497523394459 : Int) * 1099511627776 = (3497523394459 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082F02LogPositive.hi = q11EdgeS000G014082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082F02AtanMagnitude : Rat := ((24533453290885100072989 : Rat) / 127344827550000000000)
def q11EdgeS000G014082F02AtanReduced : Rat := ((127344827550000000000 : Rat) / 24533453290885100072989)
def q11EdgeS000G014082F02AtanRatio : Rat := ((127344827550000000000 : Rat) / 24533453290885100072989)
def q11EdgeS000G014082F02AtanDown : Rat := ((5707191603 : Rat) / 1099511627776)
def q11EdgeS000G014082F02AtanUp : Rat := ((1426797901 : Rat) / 274877906944)
def q11EdgeS000G014082F02AtanIndex : Nat := 0
theorem q11EdgeS000G014082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082F02AtanArgument = q11EdgeS000G014082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082F02AtanArgument = N3.frac (24533453290885100072989) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (24533453290885100072989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533453290885100072989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082F02AtanMagnitude = N3.frac (24533453290885100072989) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24533453290885100072989 : Int) * 127344827550000000000 = (24533453290885100072989 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082F02AtanArgument = q11EdgeS000G014082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082F02AtanMagnitude = q11EdgeS000G014082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G014082F02AtanMagnitude = N3.frac (24533453290885100072989) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (24533453290885100072989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24406108463335100072988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (24533453290885100072989 : Int) = (127344827550000000000 : Int) * 1 * (24533453290885100072989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082F02AtanMagnitude) = N3.frac (127344827550000000000) (24533453290885100072989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082F02AtanReduced = N3.frac (127344827550000000000) (24533453290885100072989) := rfl
  have hInt14 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 24533453290885100072989 = (127344827550000000000 : Int) * 24533453290885100072989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082F02AtanMagnitude) = q11EdgeS000G014082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082F02AtanIndex_exact : atIdx q11EdgeS000G014082F02AtanReduced = q11EdgeS000G014082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G014082F02AtanReduced = N3.frac (127344827550000000000) (24533453290885100072989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24533453290885100072989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24533453290885100072988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 24533453290885100072989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23514694670485100072988 rfl
  have hBridge13 : q11EdgeS000G014082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082F02AtanIndex]
theorem q11EdgeS000G014082F02AtanRatio_exact : (q11EdgeS000G014082F02AtanReduced - (q11EdgeS000G014082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082F02AtanReduced * ((q11EdgeS000G014082F02AtanIndex : Rat) / 4)) = q11EdgeS000G014082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G014082F02AtanReduced = N3.frac (127344827550000000000) (24533453290885100072989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 24533453290885100072989) * (24533453290885100072989 : Int) = (127344827550000000000 : Int) * 24533453290885100072989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082F02AtanReduced - ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (24533453290885100072989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24533453290885100072989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082F02AtanReduced * ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082F02AtanReduced * ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (24533453290885100072989 : Int) = (127344827550000000000 : Int) * 24533453290885100072989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F02AtanReduced - ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F02AtanReduced * ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (24533453290885100072989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082F02AtanRatio = N3.frac (127344827550000000000) (24533453290885100072989) := rfl
  have hInt35 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24533453290885100072989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 24533453290885100072989 = (127344827550000000000 : Int) * 24533453290885100072989 := rfl
  have hBridge38 : ((q11EdgeS000G014082F02AtanReduced - ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082F02AtanReduced * ((q11EdgeS000G014082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082F02AtanDown_exact : rdn q11EdgeS000G014082F02AtanRatio = q11EdgeS000G014082F02AtanDown := by
  have hBridge1 : q11EdgeS000G014082F02AtanRatio = N3.frac (127344827550000000000) (24533453290885100072989) := rfl
  have hInt2 : 0 < (24533453290885100072989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5707191603 : Int) * 24533453290885100072989 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14022350454422492088633 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((5707191603 : Int)+1) * 24533453290885100072989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10511102836462607984355 rfl
  have hBridge5 : (rdn q11EdgeS000G014082F02AtanRatio) = N3.frac (5707191603) 1099511627776 := root129_rdn_cert (5707191603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5707191603 : Int) * 1099511627776 = (5707191603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082F02AtanRatio) = q11EdgeS000G014082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082F02AtanUp_exact : rup q11EdgeS000G014082F02AtanRatio = q11EdgeS000G014082F02AtanUp := by
  have hBridge1 : q11EdgeS000G014082F02AtanRatio = N3.frac (127344827550000000000) (24533453290885100072989) := rfl
  have hInt2 : 0 < (24533453290885100072989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5707191604 : Int)-1) * 24533453290885100072989 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14022350454422492088632 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (5707191604 : Int) * 24533453290885100072989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10511102836462607984356 rfl
  have hBridge5 : (rup q11EdgeS000G014082F02AtanRatio) = N3.frac (5707191604) 1099511627776 := root129_rup_cert (5707191604 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082F02AtanUp = N3.frac (1426797901) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5707191604 : Int) * 274877906944 = (1426797901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082F02AtanRatio) = q11EdgeS000G014082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082F02AtanH0 : Rat := ((994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G014082F02AtanH1 : Rat := ((822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G014082F02AtanH2 : Rat := ((136044605818184486185813492693950840384890387525493170341789844157360539957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G014082F02AtanH3 : Rat := ((16076181124455511108191606117665914353686903938551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G014082F02AtanH4 : Rat := ((13297890867436980738381455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G014082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082F02AtanP1 : Rat := ((32572035993353709609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G014082F02AtanP2 : Rat := ((1060937528752329580279961023961498932881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G014082F02AtanP3 : Rat := ((34556895373220615269945886242791037812351684604436255753529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G014082F02AtanP4 : Rat := ((1125588439915100154852998590760345209275839147963192819610026392457301742960161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G014082F02AtanP5 : Rat := ((36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G014082F02AtanP6 : Rat := ((1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G014082F02AtanH6_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 6 0 = q11EdgeS000G014082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082F02AtanH5_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 5 1 = q11EdgeS000G014082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-32572035993353709609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH6)) = q11EdgeS000G014082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F02AtanDown ^ 2) 5 0 q11EdgeS000G014082F02AtanH6 q11EdgeS000G014082F02AtanH5 q11EdgeS000G014082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4d08f0f0301d68e : q11EdgeS000G014082F02AtanH4 = N3.frac (13297890867436980738381455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanH4_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 4 2 = q11EdgeS000G014082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH4 = N3.frac (13297890867436980738381455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a4d08f0f0301d68e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32572035993353709609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-32572035993353709609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH5) = N3.frac (-32572035993353709609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-32572035993353709609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297890867436980738381455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH5)) = N3.frac (13297890867436980738381455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297890867436980738381455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297890867436980738381455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH5)) = q11EdgeS000G014082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F02AtanDown ^ 2) 4 1 q11EdgeS000G014082F02AtanH5 q11EdgeS000G014082F02AtanH4 q11EdgeS000G014082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e704f23ceb507f2d : q11EdgeS000G014082F02AtanH3 = N3.frac (16076181124455511108191606117665914353686903938551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanH3_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 3 3 = q11EdgeS000G014082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH3 = N3.frac (16076181124455511108191606117665914353686903938551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e704f23ceb507f2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F02AtanH4 = N3.frac (13297890867436980738381455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a4d08f0f0301d68e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32572035993353709609 : Int) * (13297890867436980738381455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-48126597774427435561006030456980361193433455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH4) = N3.frac (-48126597774427435561006030456980361193433455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-48126597774427435561006030456980361193433455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076181124455511108191606117665914353686903938551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH4)) = N3.frac (16076181124455511108191606117665914353686903938551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076181124455511108191606117665914353686903938551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076181124455511108191606117665914353686903938551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH4)) = q11EdgeS000G014082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F02AtanDown ^ 2) 3 2 q11EdgeS000G014082F02AtanH4 q11EdgeS000G014082F02AtanH3 q11EdgeS000G014082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5ee52c2e6b7ca58 : q11EdgeS000G014082F02AtanH2 = N3.frac (136044605818184486185813492693950840384890387525493170341789844157360539957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanH2_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 2 4 = q11EdgeS000G014082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH2 = N3.frac (136044605818184486185813492693950840384890387525493170341789844157360539957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5ee52c2e6b7ca58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F02AtanH3 = N3.frac (16076181124455511108191606117665914353686903938551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e704f23ceb507f2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-32572035993353709609 : Int) * (16076181124455511108191606117665914353686903938551 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-523633950221438420082972650777066765174506785897886714766668434236559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH3) = N3.frac (-523633950221438420082972650777066765174506785897886714766668434236559) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-523633950221438420082972650777066765174506785897886714766668434236559 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136044605818184486185813492693950840384890387525493170341789844157360539957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH3)) = N3.frac (136044605818184486185813492693950840384890387525493170341789844157360539957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136044605818184486185813492693950840384890387525493170341789844157360539957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136044605818184486185813492693950840384890387525493170341789844157360539957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH3)) = q11EdgeS000G014082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F02AtanDown ^ 2) 2 3 q11EdgeS000G014082F02AtanH3 q11EdgeS000G014082F02AtanH2 q11EdgeS000G014082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74b6aa42816fcf86 : q11EdgeS000G014082F02AtanH1 = N3.frac (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanH1_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 1 5 = q11EdgeS000G014082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH1 = N3.frac (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74b6aa42816fcf86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F02AtanH2 = N3.frac (136044605818184486185813492693950840384890387525493170341789844157360539957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5ee52c2e6b7ca58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-32572035993353709609 : Int) * (136044605818184486185813492693950840384890387525493170341789844157360539957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-4431249797411522582289037529711059298236949384257842737927959582749173145494389603361219346813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH2) = N3.frac (-4431249797411522582289037529711059298236949384257842737927959582749173145494389603361219346813) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-4431249797411522582289037529711059298236949384257842737927959582749173145494389603361219346813 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH2)) = N3.frac (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH2)) = q11EdgeS000G014082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F02AtanDown ^ 2) 1 4 q11EdgeS000G014082F02AtanH2 q11EdgeS000G014082F02AtanH1 q11EdgeS000G014082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d6f563d26f7769aa : q11EdgeS000G014082F02AtanH0 = N3.frac (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanH0_exact : hsum (-q11EdgeS000G014082F02AtanDown ^ 2) 0 6 = q11EdgeS000G014082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge8 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (-32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082F02AtanH0 = N3.frac (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6f563d26f7769aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082F02AtanH1 = N3.frac (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74b6aa42816fcf86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-32572035993353709609 : Int) * (822341715080158147154336489762688430944146530259158542901397235132806346906110128590030319812541321 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-8928447980809044071916210270823896141201942927988484415778139676538371802705723098697734830396638755376935232315751163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH1) = N3.frac (-8928447980809044071916210270823896141201942927988484415778139676538371802705723098697734830396638755376935232315751163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-8928447980809044071916210270823896141201942927988484415778139676538371802705723098697734830396638755376935232315751163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH1)) = N3.frac (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082F02AtanDown ^ 2)) * q11EdgeS000G014082F02AtanH1)) = q11EdgeS000G014082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082F02AtanDown ^ 2) 0 5 q11EdgeS000G014082F02AtanH1 q11EdgeS000G014082F02AtanH0 q11EdgeS000G014082F02AtanH1_exact hBridge33
theorem q11EdgeS000G014082F02AtanP0_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d9501af14a251ea : q11EdgeS000G014082F02AtanP1 = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanP1_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP1 = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d9501af14a251ea
  have hBridge2 : q11EdgeS000G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge10 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (32572035993353709609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02AtanP0 * (q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32572035993353709609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (32572035993353709609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F02AtanP0 * (q11EdgeS000G014082F02AtanDown ^ 2)) = q11EdgeS000G014082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02AtanDown ^ 2) 0 q11EdgeS000G014082F02AtanP0 q11EdgeS000G014082F02AtanP1 q11EdgeS000G014082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bc48126bbd1646c : q11EdgeS000G014082F02AtanP2 = N3.frac (1060937528752329580279961023961498932881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanP2_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP2 = N3.frac (1060937528752329580279961023961498932881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bc48126bbd1646c
  have hBridge2 : q11EdgeS000G014082F02AtanP1 = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d9501af14a251ea
  have hBridge3 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge10 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32572035993353709609 : Int) * (32572035993353709609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1060937528752329580279961023961498932881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02AtanP1 * (q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (1060937528752329580279961023961498932881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1060937528752329580279961023961498932881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1060937528752329580279961023961498932881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F02AtanP1 * (q11EdgeS000G014082F02AtanDown ^ 2)) = q11EdgeS000G014082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02AtanDown ^ 2) 1 q11EdgeS000G014082F02AtanP1 q11EdgeS000G014082F02AtanP2 q11EdgeS000G014082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1dec57383917342b : q11EdgeS000G014082F02AtanP3 = N3.frac (34556895373220615269945886242791037812351684604436255753529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanP3_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP3 = N3.frac (34556895373220615269945886242791037812351684604436255753529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dec57383917342b
  have hBridge2 : q11EdgeS000G014082F02AtanP2 = N3.frac (1060937528752329580279961023961498932881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bc48126bbd1646c
  have hBridge3 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge10 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1060937528752329580279961023961498932881 : Int) * (32572035993353709609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34556895373220615269945886242791037812351684604436255753529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02AtanP2 * (q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (34556895373220615269945886242791037812351684604436255753529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34556895373220615269945886242791037812351684604436255753529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34556895373220615269945886242791037812351684604436255753529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F02AtanP2 * (q11EdgeS000G014082F02AtanDown ^ 2)) = q11EdgeS000G014082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02AtanDown ^ 2) 2 q11EdgeS000G014082F02AtanP2 q11EdgeS000G014082F02AtanP3 q11EdgeS000G014082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5e741ae4d2437ab : q11EdgeS000G014082F02AtanP4 = N3.frac (1125588439915100154852998590760345209275839147963192819610026392457301742960161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanP4_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP4 = N3.frac (1125588439915100154852998590760345209275839147963192819610026392457301742960161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5e741ae4d2437ab
  have hBridge2 : q11EdgeS000G014082F02AtanP3 = N3.frac (34556895373220615269945886242791037812351684604436255753529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dec57383917342b
  have hBridge3 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge10 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34556895373220615269945886242791037812351684604436255753529 : Int) * (32572035993353709609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1125588439915100154852998590760345209275839147963192819610026392457301742960161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02AtanP3 * (q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (1125588439915100154852998590760345209275839147963192819610026392457301742960161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1125588439915100154852998590760345209275839147963192819610026392457301742960161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1125588439915100154852998590760345209275839147963192819610026392457301742960161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F02AtanP3 * (q11EdgeS000G014082F02AtanDown ^ 2)) = q11EdgeS000G014082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02AtanDown ^ 2) 3 q11EdgeS000G014082F02AtanP3 q11EdgeS000G014082F02AtanP4 q11EdgeS000G014082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f171ee8a894eb20 : q11EdgeS000G014082F02AtanP5 = N3.frac (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanP5_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP5 = N3.frac (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f171ee8a894eb20
  have hBridge2 : q11EdgeS000G014082F02AtanP4 = N3.frac (1125588439915100154852998590760345209275839147963192819610026392457301742960161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5e741ae4d2437ab
  have hBridge3 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge10 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1125588439915100154852998590760345209275839147963192819610026392457301742960161 : Int) * (32572035993353709609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02AtanP4 * (q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F02AtanP4 * (q11EdgeS000G014082F02AtanDown ^ 2)) = q11EdgeS000G014082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02AtanDown ^ 2) 4 q11EdgeS000G014082F02AtanP4 q11EdgeS000G014082F02AtanP5 q11EdgeS000G014082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0fc179a00ea754b : q11EdgeS000G014082F02AtanP6 = N3.frac (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanP6_exact : (q11EdgeS000G014082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G014082F02AtanP6 = N3.frac (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f0fc179a00ea754b
  have hBridge2 : q11EdgeS000G014082F02AtanP5 = N3.frac (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f171ee8a894eb20
  have hBridge3 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5707191603 : Int) * (5707191603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (32572035993353709609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082F02AtanDown ^ 2) = (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanDown) := pow_two q11EdgeS000G014082F02AtanDown
  have hBridge10 : (q11EdgeS000G014082F02AtanDown ^ 2) = N3.frac (32572035993353709609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36662707178617491555049033791193134977653142909413549397709889957415046055115751205772330049887049 : Int) * (32572035993353709609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082F02AtanP5 * (q11EdgeS000G014082F02AtanDown ^ 2)) = N3.frac (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082F02AtanP5 * (q11EdgeS000G014082F02AtanDown ^ 2)) = q11EdgeS000G014082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082F02AtanDown ^ 2) 5 q11EdgeS000G014082F02AtanP5 q11EdgeS000G014082F02AtanP6 q11EdgeS000G014082F02AtanP5_exact hBridge19
def q11EdgeS000G014082F02AtanSeries : QI := ⟨((89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Rat) / (5005 * 2 ^ 520)), ((89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G014082F02AtanShifted : QI := ⟨((89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Rat) / (5005 * 2 ^ 520)), ((89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G014082F02AtanPositive : QI := ⟨((512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G014082F02AtanValue : QI := ⟨((860700842915 : Rat) / 549755813888), ((215175210729 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2450baaa69ddb571 : q11EdgeS000G014082F02AtanSeries.lo = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84313f3e5a9d7bdc : q11EdgeS000G014082F02AtanSeries.hi = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanSeries_exact : atser q11EdgeS000G014082F02AtanRatio = q11EdgeS000G014082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082F02AtanRatio q11EdgeS000G014082F02AtanDown q11EdgeS000G014082F02AtanUp q11EdgeS000G014082F02AtanH0 q11EdgeS000G014082F02AtanP6 q11EdgeS000G014082F02AtanSeries
    q11EdgeS000G014082F02AtanDown_exact q11EdgeS000G014082F02AtanUp_exact q11EdgeS000G014082F02AtanH0_exact q11EdgeS000G014082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02AtanDown = N3.frac (5707191603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082F02AtanUp = N3.frac (1426797901) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G014082F02AtanH0 = N3.frac (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6f563d26f7769aa
  have hBridge7 : q11EdgeS000G014082F02AtanP6 = N3.frac (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f0fc179a00ea754b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5707191603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5707191603 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5707191603 : Int) * (994157274615478997973456965010888747720795528296323063955388074128472796104681154209314763278022668464067344274275469198597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (5673846049746826791056967607592009064559309627572723886381422783272361485142567392295749321364263727901778054468655086719117937780991 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanH0) = N3.frac (5673846049746826791056967607592009064559309627572723886381422783272361485142567392295749321364263727901778054468655086719117937780991) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5707191603 : Int) * (1194179017835716366731460955625113234624736132931420786420199796441758268019253212646521468557131455017519155595953841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) = N3.frac (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) / (13 : Rat)) = N3.frac (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5673846049746826791056967607592009064559309627572723886381422783272361485142567392295749321364263727901778054468655086719117937780991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanH0) - ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) / (13 : Rat))) = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5673846049746826791056967607592009064559309627572723886381422783272361485142567392295749321364263727901778054468655086719117937780991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6815408463070787681699462521866001868574462913956896487117020707834712065795305377547000732508489165843157542708878222130797123 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (89170366818746312267941180311811841216049699339020960420710806275994791398661737398515406438728596083943918521575377982875414670448646723065453476324577197763 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanH0) + ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) / (13 : Rat))) = N3.frac (89170366818746312267941180311811841216049699339020960420710806275994791398661737398515406438728596083943918521575377982875414670448646723065453476324577197763) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1426797901 : Int) * 1099511627776 - (5707191603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G014082F02AtanUp - q11EdgeS000G014082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((89170366818746312267941180311811841216049699339020960420710806275994791398661737398515406438728596083943918521575377982875414670448646723065453476324577197763 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanH0) + ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F02AtanUp - q11EdgeS000G014082F02AtanDown)) = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082F02AtanSeries.lo = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2450baaa69ddb571
  have hBridge52 : q11EdgeS000G014082F02AtanSeries.hi = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84313f3e5a9d7bdc
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanH0) - ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) / (13 : Rat))) = q11EdgeS000G014082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanH0) + ((q11EdgeS000G014082F02AtanDown * q11EdgeS000G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G014082F02AtanUp - q11EdgeS000G014082F02AtanDown)) = q11EdgeS000G014082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_721ceb24861cf438 : q11EdgeS000G014082F02AtanShifted.lo = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74c919493388cb73 : q11EdgeS000G014082F02AtanShifted.hi = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanShifted_exact : atanS q11EdgeS000G014082F02AtanReduced = q11EdgeS000G014082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082F02AtanReduced q11EdgeS000G014082F02AtanRatio q11EdgeS000G014082F02AtanIndex q11EdgeS000G014082F02AtanSeries q11EdgeS000G014082F02AtanShifted
    q11EdgeS000G014082F02AtanIndex_exact q11EdgeS000G014082F02AtanRatio_exact q11EdgeS000G014082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02AtanSeries.lo = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2450baaa69ddb571
  have hBridge5 : q11EdgeS000G014082F02AtanSeries.hi = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84313f3e5a9d7bdc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082F02AtanSeries.lo) = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082F02AtanSeries.hi) = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082F02AtanShifted.lo = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_721ceb24861cf438
  have hBridge17 : q11EdgeS000G014082F02AtanShifted.hi = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74c919493388cb73
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082F02AtanSeries.lo) = q11EdgeS000G014082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082F02AtanSeries.hi) = q11EdgeS000G014082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_18ada4fcf5df7b1c : q11EdgeS000G014082F02AtanPositive.lo = N3.frac (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_997475d5b3a95df9 : q11EdgeS000G014082F02AtanPositive.hi = N3.frac (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082F02AtanPositive_exact : atanP q11EdgeS000G014082F02AtanMagnitude = q11EdgeS000G014082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082F02AtanMagnitude q11EdgeS000G014082F02AtanReduced q11EdgeS000G014082F02AtanShifted q11EdgeS000G014082F02AtanPositive
    q11EdgeS000G014082F02AtanReduced_exact q11EdgeS000G014082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02AtanMagnitude = N3.frac (24533453290885100072989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (24533453290885100072989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24406108463335100072988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082F02AtanShifted.lo = N3.frac (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_721ceb24861cf438
  have hBridge24 : q11EdgeS000G014082F02AtanShifted.hi = N3.frac (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74c919493388cb73
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (89170366834370663762272721429876735351164496699292694124748986886044871981586722951308333367430728129776695837230311773138054818040363841340291344282559528643 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F02AtanShifted.hi) = N3.frac (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (89170366818746312267941180306563976699485192824112374278873984837192454954914927103435300493695867793281533380864187418843878012749415415179617245283863413053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F02AtanShifted.lo) = N3.frac (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082F02AtanPositive.lo = N3.frac (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ada4fcf5df7b1c
  have hBridge46 : q11EdgeS000G014082F02AtanPositive.hi = N3.frac (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_997475d5b3a95df9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082F02AtanShifted.hi) = q11EdgeS000G014082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082F02AtanShifted.lo) = q11EdgeS000G014082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082F02AtanValue_exact : atanI q11EdgeS000G014082F02AtanArgument = q11EdgeS000G014082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082F02AtanArgument q11EdgeS000G014082F02AtanMagnitude q11EdgeS000G014082F02AtanPositive q11EdgeS000G014082F02AtanValue
    q11EdgeS000G014082F02AtanMagnitude_exact q11EdgeS000G014082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02AtanArgument = N3.frac (24533453290885100072989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (24533453290885100072989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533453290885100072989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082F02AtanPositive.lo = N3.frac (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ada4fcf5df7b1c
  have hBridge10 : q11EdgeS000G014082F02AtanPositive.hi = N3.frac (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_997475d5b3a95df9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721401685830 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63970565424396178177770399096192817122513574699233786809368248667770190904402130217134607366690062621822618186409364572249295238023808721936348338166593528901416527748661248 rfl
  have hInt13 : (512996387526432894207791012714082908430251839855450956506760176611489737198786198709902108302321315853451508696747197590477758206127330233603434723671676637743211178102593673 : Int) * 1099511627776 < ((1721401685830 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263695834426007623010549889556249858014372294109676998617909217278652802115705792726680728875132943508981138894759398535773352142219319122701837273529944071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G014082F02AtanPositive.lo) = N3.frac (1721401685830) 1099511627776 := root129_rdn_cert (1721401685830 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721401685832 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63970567225761261622921926439955315267516423435914250517727643338077829217660240946371112644625976563948064526636348837583645003310370686551215883967062207319828135344603135 rfl
  have hInt17 : (512996387526730905064042296776386394543044624310248439044543967414290784065426671501210170702299916006204932196048012685872800566463192444112738064084677710079309515829045111 : Int) * 1099511627776 ≤ (1721401685832 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263695832624642539565398362212487359869369445372996534909549822608345163802447681997444223597197029566855692554532414270439002376932757158086969727729475392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G014082F02AtanPositive.hi) = N3.frac (1721401685832) 1099511627776 := root129_rup_cert (1721401685832 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082F02AtanValue.lo = N3.frac (860700842915) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G014082F02AtanValue.hi = N3.frac (215175210729) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721401685830 : Int) * 549755813888 = (860700842915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082F02AtanPositive.lo) = q11EdgeS000G014082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721401685832 : Int) * 137438953472 = (215175210729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082F02AtanPositive.hi) = q11EdgeS000G014082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082F02 : EV := ⟨⟨((807278036525 : Rat) / 274877906944), ((1614556073103 : Rat) / 549755813888)⟩, ⟨((218595212151 : Rat) / 137438953472), ((3497523394459 : Rat) / 2199023255552)⟩, ⟨((860700842915 : Rat) / 549755813888), ((215175210729 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G014082F02AtU_exact : edge q11EdgeS000G014082F02U q11EdgeS000G014082Y = q11EdgeS000G014082F02 := by
  refine q11Edge082_exact q11EdgeS000G014082F02U q11EdgeS000G014082Y q11EdgeS000G014082F02LogArgument q11EdgeS000G014082F02AtanArgument q11EdgeS000G014082F02LogValue q11EdgeS000G014082F02AtanValue q11EdgeS000G014082F02
    q11EdgeS000G014082F02LogArgument_exact q11EdgeS000G014082F02AtanArgument_exact q11EdgeS000G014082F02LogValue_exact q11EdgeS000G014082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082F02U = N3.frac (24533453290885100072989) (5000618474289343805000) := rfl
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
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (24533453290885100072989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24533453290885100072989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082F02LogValue.lo = N3.frac (218595212151) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G014082F02LogValue.hi = N3.frac (3497523394459) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218595212151 : Int) * (137438953472 : Int) = (218595212151 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) = N3.frac (218595212151) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497523394459 : Int) * (2199023255552 : Int) = (3497523394459 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) = N3.frac (3497523394459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082F02AtanValue.lo = N3.frac (860700842915) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G014082F02AtanValue.hi = N3.frac (215175210729) (137438953472) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218595212151 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81156258679 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) - (1 : Rat)) = N3.frac (81156258679) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687279769819076751480806440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24533453290885100072989 : Int) * (81156258679 : Int) * (687279769819076751480806440960000 : Int) = (1991043281564235014390297064721531 : Int) * 5000618474289343805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) - (1 : Rat))) = N3.frac (1991043281564235014390297064721531) (687279769819076751480806440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (860700842915 : Int) * (4295498561369229696755040256 : Int) = (171259063145547366106640625 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.lo) = N3.frac (171259063145547366106640625) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687279769819076751480806440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687279769819076751480806440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1991043281564235014390297064721531 : Int) * 4295498561369229696755040256 + (171259063145547366106640625 : Int) * 687279769819076751480806440960000) * (687279769819076751480806440960000 : Int) = (2018444731667522592967359564721531 : Int) * 687279769819076751480806440960000 * 4295498561369229696755040256 := rfl
  have hBridge57 : ((q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.lo)) = N3.frac (2018444731667522592967359564721531) (687279769819076751480806440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497523394459 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298500138907 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298500138907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24533453290885100072989 : Int) * (1298500138907 : Int) * (10996476317105228023692903055360000 : Int) = (31856692506082698721752812338683023 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) - (1 : Rat))) = N3.frac (31856692506082698721752812338683023) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (63169096490723966128750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (215175210729 : Int) * (63169096490723966128750592 : Int) = (2518515634496269741171875 : Int) * 1000123694857868761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.hi) = N3.frac (2518515634496269741171875) (63169096490723966128750592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (63169096490723966128750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31856692506082698721752812338683023 : Int) * 63169096490723966128750592 + (2518515634496269741171875 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (32295115707735809358296012338683023 : Int) * 10996476317105228023692903055360000 * 63169096490723966128750592 := rfl
  have hBridge77 : ((q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.hi)) = N3.frac (32295115707735809358296012338683023) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687279769819076751480806440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3229112146100 : Int) * 687279769819076751480806440960000 ≤ (2018444731667522592967359564721531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56363331994565516604829708845056 rfl
  have hInt80 : (2018444731667522592967359564721531 : Int) * 1099511627776 < ((3229112146100 : Int)+1) * 687279769819076751480806440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630916437824511234875976732114943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.lo))) = N3.frac (3229112146100) 1099511627776 := root129_rdn_cert (3229112146100 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3229112146206 : Int)-1) * 10996476317105228023692903055360000 < (32295115707735809358296012338683023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6749006491961761234619701917646847 rfl
  have hInt84 : (32295115707735809358296012338683023 : Int) * 1099511627776 ≤ (3229112146206 : Int) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4247469825143466789073201137713152 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.hi))) = N3.frac (3229112146206) 1099511627776 := root129_rup_cert (3229112146206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082F02.g.lo = N3.frac (807278036525) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3229112146100 : Int) * 274877906944 = (807278036525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.lo))) = q11EdgeS000G014082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082F02.g.hi = N3.frac (1614556073103) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3229112146206 : Int) * 549755813888 = (1614556073103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082F02AtanValue.hi))) = q11EdgeS000G014082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082F02.l.lo = N3.frac (218595212151) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218595212151 : Int) * 137438953472 = (218595212151 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.lo) = q11EdgeS000G014082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082F02.l.hi = N3.frac (3497523394459) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497523394459 : Int) * 2199023255552 = (3497523394459 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082F02LogValue.hi) = q11EdgeS000G014082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082F02.a.lo = N3.frac (860700842915) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860700842915 : Int) * 549755813888 = (860700842915 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G014082F02AtanValue.lo = q11EdgeS000G014082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082F02.a.hi = N3.frac (215175210729) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215175210729 : Int) * 137438953472 = (215175210729 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G014082F02AtanValue.hi = q11EdgeS000G014082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082F02_exact : edge (q11EdgeS000G014082X + frequencyEdge 2) q11EdgeS000G014082Y = q11EdgeS000G014082F02 := by
  rw [q11EdgeS000G014082F02U_exact]
  exact q11EdgeS000G014082F02AtU_exact

end Li2Lean.P0.Q11Data
end
