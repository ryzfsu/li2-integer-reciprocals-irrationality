/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082F02U : Rat := ((24734032178031487706101 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082F02LogArgument : Rat := ((614026745913131302213850573311591502952622201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082F02AtanArgument : Rat := ((24734032178031487706101 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082F02U_exact : q11EdgeS003G018082X + frequencyEdge 2 = q11EdgeS003G018082F02U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 2 + (5 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (24734032178031487706101 : Int) * 5085978456903348245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G018082X + frequencyEdge 2) = N3.frac (24734032178031487706101) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082F02U = N3.frac (24734032178031487706101) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24734032178031487706101 : Int) * 5085978456903348245000 = (24734032178031487706101 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X + frequencyEdge 2) = q11EdgeS003G018082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082F02LogArgument_exact : q11EdgeS003G018082F02U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082F02LogArgument := by
  have hBridge1 : q11EdgeS003G018082F02U = N3.frac (24734032178031487706101) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24734032178031487706101 : Int) * (24734032178031487706101 : Int) * (25867176864084963361486857491744580025000000 : Int) = (611772347783897059555828073311591502952622201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082F02U * q11EdgeS003G018082F02U) = N3.frac (611772347783897059555828073311591502952622201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02U ^ 2) = (q11EdgeS003G018082F02U * q11EdgeS003G018082F02U) := pow_two q11EdgeS003G018082F02U
  have hBridge8 : (q11EdgeS003G018082F02U ^ 2) = N3.frac (611772347783897059555828073311591502952622201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((611772347783897059555828073311591502952622201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (614026745913131302213850573311591502952622201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082F02U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (614026745913131302213850573311591502952622201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082F02LogArgument = N3.frac (614026745913131302213850573311591502952622201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (614026745913131302213850573311591502952622201 : Int) * 25867176864084963361486857491744580025000000 = (614026745913131302213850573311591502952622201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082F02U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082F02AtanArgument_exact : q11EdgeS003G018082F02U / q11EdgeS003G018082Y = q11EdgeS003G018082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G018082F02U = N3.frac (24734032178031487706101) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24734032178031487706101 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (24734032178031487706101 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082F02U / q11EdgeS003G018082Y) = N3.frac (24734032178031487706101) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082F02AtanArgument = N3.frac (24734032178031487706101) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24734032178031487706101 : Int) * 1501465327350000000000 = (24734032178031487706101 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082F02U / q11EdgeS003G018082Y) = q11EdgeS003G018082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082F02LogK : Int := 5
def q11EdgeS003G018082F02LogDown : Rat := ((407810223191 : Rat) / 549755813888)
def q11EdgeS003G018082F02LogUp : Rat := ((815620446383 : Rat) / 1099511627776)
def q11EdgeS003G018082F02LogY : Rat := ((-141945590697 : Rat) / 957566037079)
theorem q11EdgeS003G018082F02LogK_exact : logRed q11EdgeS003G018082F02LogArgument = q11EdgeS003G018082F02LogK := by
  have hBridge1 : q11EdgeS003G018082F02LogArgument = N3.frac (614026745913131302213850573311591502952622201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9441476459206438970092977952359808692782199 : Int) * 614026745913131302213850573311591502952622201 + (224118739254889289042618978080507859489759569 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082F02LogArgument.num = (614026745913131302213850573311591502952622201 : Int) ∧ q11EdgeS003G018082F02LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-9441476459206438970092977952359808692782199) (224118739254889289042618978080507859489759569) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 614026745913131302213850573311591502952622201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (614026745913131302213850573311591502952622201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 614026745913131302213850573311591502952622201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (413874829825359413783789719867913280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (614026745913131302213850573311591502952622201 : Int) * 1 * (413874829825359413783789719867913280400000000 : Int) = (614026745913131302213850573311591502952622201 : Int) * 25867176864084963361486857491744580025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082F02LogArgument / pow2z (4 : Int)) = N3.frac (614026745913131302213850573311591502952622201) (413874829825359413783789719867913280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (413874829825359413783789719867913280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413874829825359413783789719867913280399999999 rfl
  have hInt41 : (4 : Int) * 413874829825359413783789719867913280400000000 < (614026745913131302213850573311591502952622201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186580918437956251506392840463121387257866602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G018082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G018082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 614026745913131302213850573311591502952622201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G018082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G018082F02LogDown_exact : rdn (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK) = q11EdgeS003G018082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogArgument = N3.frac (614026745913131302213850573311591502952622201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (827749659650718827567579439735826560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (614026745913131302213850573311591502952622201 : Int) * 1 * (827749659650718827567579439735826560800000000 : Int) = (614026745913131302213850573311591502952622201 : Int) * 25867176864084963361486857491744580025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK) = N3.frac (614026745913131302213850573311591502952622201) (827749659650718827567579439735826560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (827749659650718827567579439735826560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815620446382 : Int) * 827749659650718827567579439735826560800000000 ≤ (614026745913131302213850573311591502952622201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79489242528606406078468583180083403465854976 rfl
  have hInt18 : (614026745913131302213850573311591502952622201 : Int) * 1099511627776 < ((815620446382 : Int)+1) * 827749659650718827567579439735826560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748260417122112421489110856555743157334145023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK)) = N3.frac (815620446382) 1099511627776 := root129_rdn_cert (815620446382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F02LogDown = N3.frac (407810223191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815620446382 : Int) * 549755813888 = (407810223191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK)) = q11EdgeS003G018082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F02LogUp_exact : rup (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK) = q11EdgeS003G018082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogArgument = N3.frac (614026745913131302213850573311591502952622201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (827749659650718827567579439735826560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (614026745913131302213850573311591502952622201 : Int) * 1 * (827749659650718827567579439735826560800000000 : Int) = (614026745913131302213850573311591502952622201 : Int) * 25867176864084963361486857491744580025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK) = N3.frac (614026745913131302213850573311591502952622201) (827749659650718827567579439735826560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (827749659650718827567579439735826560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815620446383 : Int)-1) * 827749659650718827567579439735826560800000000 < (614026745913131302213850573311591502952622201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79489242528606406078468583180083403465854975 rfl
  have hInt18 : (614026745913131302213850573311591502952622201 : Int) * 1099511627776 ≤ (815620446383 : Int) * 827749659650718827567579439735826560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748260417122112421489110856555743157334145024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK)) = N3.frac (815620446383) 1099511627776 := root129_rup_cert (815620446383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F02LogUp = N3.frac (815620446383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815620446383 : Int) * 1099511627776 = (815620446383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082F02LogArgument / pow2z q11EdgeS003G018082F02LogK)) = q11EdgeS003G018082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F02LogY_exact : logCoordinate q11EdgeS003G018082F02LogDown = q11EdgeS003G018082F02LogY := by
  have hBridge1 : q11EdgeS003G018082F02LogDown = N3.frac (407810223191) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407810223191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141945590697 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082F02LogDown - (1 : Rat)) = N3.frac (-141945590697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407810223191 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957566037079 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082F02LogDown + (1 : Rat)) = N3.frac (957566037079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141945590697 : Int) * 549755813888 * (957566037079 : Int) = (-141945590697 : Int) * 549755813888 * (957566037079 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082F02LogDown - (1 : Rat)) / (q11EdgeS003G018082F02LogDown + (1 : Rat))) = N3.frac (-141945590697) (957566037079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082F02LogDown = ((q11EdgeS003G018082F02LogDown - (1 : Rat)) / (q11EdgeS003G018082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082F02LogDown = N3.frac (-141945590697) (957566037079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt23 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141945590697 : Int) * 957566037079 = (-141945590697 : Int) * 957566037079 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082F02LogDown = q11EdgeS003G018082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082F02LogH0 : Rat := ((251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292 : Rat) / 249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385)
def q11EdgeS003G018082F02LogH1 : Rat := ((275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169 : Rat) / 816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955)
def q11EdgeS003G018082F02LogH2 : Rat := ((60309184056580807225383125421725584668643408800320727904118744076300125792 : Rat) / 296806313161536059105858713850274676146291923124320008075643101999607905585)
def q11EdgeS003G018082F02LogH3 : Rat := ((9409326134923334510648932137488215338732340040215 : Rat) / 64738951547318618265479777063212162981027661600237)
def q11EdgeS003G018082F02LogH4 : Rat := ((10267596825503871107886932 : Rat) / 90776338821350899482371859)
def q11EdgeS003G018082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F02LogP1 : Rat := ((20148550718320252945809 : Rat) / 916932715367180802852241)
def q11EdgeS003G018082F02LogP2 : Rat := ((405964096048723580966545646031023342290664481 : Rat) / 840765604510631406045191909911846272480878722081)
def q11EdgeS003G018082F02LogP3 : Rat := ((8179588179054741667919315954317048780205625807721073587960294110129 : Rat) / 770925488731262491184048607403310847133225774348883137858813251947033521)
def q11EdgeS003G018082F02LogP4 : Rat := ((164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361 : Rat) / 706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561)
def q11EdgeS003G018082F02LogP5 : Rat := ((3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049 : Rat) / 648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201)
def q11EdgeS003G018082F02LogP6 : Rat := ((66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641 : Rat) / 594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441)
theorem q11EdgeS003G018082F02LogH6_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 6 0 = q11EdgeS003G018082F02LogH6 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082F02LogH5_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 5 1 = q11EdgeS003G018082F02LogH5 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20148550718320252945809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 916932715367180802852241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH6)) = q11EdgeS003G018082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 5 0 q11EdgeS003G018082F02LogH6 q11EdgeS003G018082F02LogH5 q11EdgeS003G018082F02LogH6_exact hBridge32
theorem q11EdgeS003G018082F02LogH4_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 4 2 = q11EdgeS003G018082F02LogH4 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH4 = N3.frac (10267596825503871107886932) (90776338821350899482371859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10086259869038988831374651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20148550718320252945809 : Int) * (1 : Int) * (10086259869038988831374651 : Int) = (20148550718320252945809 : Int) * 916932715367180802852241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH5) = N3.frac (20148550718320252945809) (10086259869038988831374651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10086259869038988831374651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90776338821350899482371859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10086259869038988831374651 + (20148550718320252945809 : Int) * 9) * (90776338821350899482371859 : Int) = (10267596825503871107886932 : Int) * 9 * 10086259869038988831374651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH5)) = N3.frac (10267596825503871107886932) (90776338821350899482371859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90776338821350899482371859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90776338821350899482371859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10267596825503871107886932 : Int) * 90776338821350899482371859 = (10267596825503871107886932 : Int) * 90776338821350899482371859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH5)) = q11EdgeS003G018082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 4 1 q11EdgeS003G018082F02LogH5 q11EdgeS003G018082F02LogH4 q11EdgeS003G018082F02LogH5_exact hBridge32
theorem q11EdgeS003G018082F02LogH3_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 3 3 = q11EdgeS003G018082F02LogH3 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH3 = N3.frac (9409326134923334510648932137488215338732340040215) (64738951547318618265479777063212162981027661600237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F02LogH4 = N3.frac (10267596825503871107886932) (90776338821350899482371859) := rfl
  have hInt19 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90776338821350899482371859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9248421649616945466497111009030308997289665942891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20148550718320252945809 : Int) * (10267596825503871107886932 : Int) * (9248421649616945466497111009030308997289665942891 : Int) = (22986355043769863450260161208272334491810585332 : Int) * 916932715367180802852241 * 90776338821350899482371859 := rfl
  have hBridge23 : ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH4) = N3.frac (22986355043769863450260161208272334491810585332) (9248421649616945466497111009030308997289665942891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9248421649616945466497111009030308997289665942891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64738951547318618265479777063212162981027661600237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9248421649616945466497111009030308997289665942891 + (22986355043769863450260161208272334491810585332 : Int) * 7) * (64738951547318618265479777063212162981027661600237 : Int) = (9409326134923334510648932137488215338732340040215 : Int) * 7 * 9248421649616945466497111009030308997289665942891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH4)) = N3.frac (9409326134923334510648932137488215338732340040215) (64738951547318618265479777063212162981027661600237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64738951547318618265479777063212162981027661600237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64738951547318618265479777063212162981027661600237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9409326134923334510648932137488215338732340040215 : Int) * 64738951547318618265479777063212162981027661600237 = (9409326134923334510648932137488215338732340040215 : Int) * 64738951547318618265479777063212162981027661600237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH4)) = q11EdgeS003G018082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 3 2 q11EdgeS003G018082F02LogH4 q11EdgeS003G018082F02LogH3 q11EdgeS003G018082F02LogH4_exact hBridge32
theorem q11EdgeS003G018082F02LogH2_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 2 4 = q11EdgeS003G018082F02LogH2 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH2 = N3.frac (60309184056580807225383125421725584668643408800320727904118744076300125792) (296806313161536059105858713850274676146291923124320008075643101999607905585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F02LogH3 = N3.frac (9409326134923334510648932137488215338732340040215) (64738951547318618265479777063212162981027661600237) := rfl
  have hInt19 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64738951547318618265479777063212162981027661600237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59361262632307211821171742770054935229258384624864001615128620399921581117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20148550718320252945809 : Int) * (9409326134923334510648932137488215338732340040215 : Int) * (59361262632307211821171742770054935229258384624864001615128620399921581117 : Int) = (189584284854719080842276530334129887877004835091345257798024735275708935 : Int) * 916932715367180802852241 * 64738951547318618265479777063212162981027661600237 := rfl
  have hBridge23 : ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH3) = N3.frac (189584284854719080842276530334129887877004835091345257798024735275708935) (59361262632307211821171742770054935229258384624864001615128620399921581117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59361262632307211821171742770054935229258384624864001615128620399921581117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296806313161536059105858713850274676146291923124320008075643101999607905585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59361262632307211821171742770054935229258384624864001615128620399921581117 + (189584284854719080842276530334129887877004835091345257798024735275708935 : Int) * 5) * (296806313161536059105858713850274676146291923124320008075643101999607905585 : Int) = (60309184056580807225383125421725584668643408800320727904118744076300125792 : Int) * 5 * 59361262632307211821171742770054935229258384624864001615128620399921581117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH3)) = N3.frac (60309184056580807225383125421725584668643408800320727904118744076300125792) (296806313161536059105858713850274676146291923124320008075643101999607905585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296806313161536059105858713850274676146291923124320008075643101999607905585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296806313161536059105858713850274676146291923124320008075643101999607905585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60309184056580807225383125421725584668643408800320727904118744076300125792 : Int) * 296806313161536059105858713850274676146291923124320008075643101999607905585 = (60309184056580807225383125421725584668643408800320727904118744076300125792 : Int) * 296806313161536059105858713850274676146291923124320008075643101999607905585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH3)) = q11EdgeS003G018082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 2 3 q11EdgeS003G018082F02LogH3 q11EdgeS003G018082F02LogH2 q11EdgeS003G018082F02LogH3_exact hBridge32
theorem q11EdgeS003G018082F02LogH1_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 1 5 = q11EdgeS003G018082F02LogH1 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH1 = N3.frac (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169) (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F02LogH2 = N3.frac (60309184056580807225383125421725584668643408800320727904118744076300125792) (296806313161536059105858713850274676146291923124320008075643101999607905585) := rfl
  have hInt19 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296806313161536059105858713850274676146291923124320008075643101999607905585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272151418665329072604601977766649720293233689911111705466123496012777124663895700624488420233665985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20148550718320252945809 : Int) * (60309184056580807225383125421725584668643408800320727904118744076300125792 : Int) * (272151418665329072604601977766649720293233689911111705466123496012777124663895700624488420233665985 : Int) = (1215142653744529569899469939587173179489311880407825619662888503891092320604460402602485259205728 : Int) * 916932715367180802852241 * 296806313161536059105858713850274676146291923124320008075643101999607905585 := rfl
  have hBridge23 : ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH2) = N3.frac (1215142653744529569899469939587173179489311880407825619662888503891092320604460402602485259205728) (272151418665329072604601977766649720293233689911111705466123496012777124663895700624488420233665985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272151418665329072604601977766649720293233689911111705466123496012777124663895700624488420233665985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272151418665329072604601977766649720293233689911111705466123496012777124663895700624488420233665985 + (1215142653744529569899469939587173179489311880407825619662888503891092320604460402602485259205728 : Int) * 3) * (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 : Int) = (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169 : Int) * 3 * 272151418665329072604601977766649720293233689911111705466123496012777124663895700624488420233665985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH2)) = N3.frac (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169) (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169 : Int) * 816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 = (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169 : Int) * 816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH2)) = q11EdgeS003G018082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 1 4 q11EdgeS003G018082F02LogH2 q11EdgeS003G018082F02LogH1 q11EdgeS003G018082F02LogH2_exact hBridge32
theorem q11EdgeS003G018082F02LogH0_exact : hsum (q11EdgeS003G018082F02LogY ^ 2) 0 6 = q11EdgeS003G018082F02LogH0 := by
  have hBridge1 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt2 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge6 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge8 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F02LogH0 = N3.frac (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292) (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F02LogH1 = N3.frac (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169) (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955) := rfl
  have hInt19 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20148550718320252945809 : Int) * (275796846626562661314300387585411239831701625552335182325112161524450401625709081832295876011283169 : Int) * (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) = (1852302250736029913357742518128515795126146796277690542460522920117521797971868585770524108093605289487520331264770262907 : Int) * 916932715367180802852241 * 816454255995987217813805933299949160879701069733335116398370488038331373991687101873465260700997955 := rfl
  have hBridge23 : ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH1) = N3.frac (1852302250736029913357742518128515795126146796277690542460522920117521797971868585770524108093605289487520331264770262907) (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 + (1852302250736029913357742518128515795126146796277690542460522920117521797971868585770524108093605289487520331264770262907 : Int) * 1) * (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) = (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292 : Int) * 1 * 249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH1)) = N3.frac (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292) (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292 : Int) * 249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 = (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292 : Int) * 249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F02LogY ^ 2) * q11EdgeS003G018082F02LogH1)) = q11EdgeS003G018082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 0 5 q11EdgeS003G018082F02LogH1 q11EdgeS003G018082F02LogH0 q11EdgeS003G018082F02LogH1_exact hBridge32
theorem q11EdgeS003G018082F02LogP0_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F02LogP0 := by
  have hBridge1 : q11EdgeS003G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082F02LogP1_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F02LogP1 := by
  have hBridge1 : q11EdgeS003G018082F02LogP1 = N3.frac (20148550718320252945809) (916932715367180802852241) := rfl
  have hBridge2 : q11EdgeS003G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt4 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge8 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge10 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20148550718320252945809 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 1 * 916932715367180802852241 := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogP0 * (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20148550718320252945809 : Int) * 916932715367180802852241 = (20148550718320252945809 : Int) * 916932715367180802852241 := rfl
  have hBridge19 : (q11EdgeS003G018082F02LogP0 * (q11EdgeS003G018082F02LogY ^ 2)) = q11EdgeS003G018082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 0 q11EdgeS003G018082F02LogP0 q11EdgeS003G018082F02LogP1 q11EdgeS003G018082F02LogP0_exact hBridge19
theorem q11EdgeS003G018082F02LogP2_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F02LogP2 := by
  have hBridge1 : q11EdgeS003G018082F02LogP2 = N3.frac (405964096048723580966545646031023342290664481) (840765604510631406045191909911846272480878722081) := rfl
  have hBridge2 : q11EdgeS003G018082F02LogP1 = N3.frac (20148550718320252945809) (916932715367180802852241) := rfl
  have hBridge3 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt4 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge8 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge10 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge9.trans hBridge8
  have hInt11 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840765604510631406045191909911846272480878722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20148550718320252945809 : Int) * (20148550718320252945809 : Int) * (840765604510631406045191909911846272480878722081 : Int) = (405964096048723580966545646031023342290664481 : Int) * 916932715367180802852241 * 916932715367180802852241 := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogP1 * (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (405964096048723580966545646031023342290664481) (840765604510631406045191909911846272480878722081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840765604510631406045191909911846272480878722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840765604510631406045191909911846272480878722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405964096048723580966545646031023342290664481 : Int) * 840765604510631406045191909911846272480878722081 = (405964096048723580966545646031023342290664481 : Int) * 840765604510631406045191909911846272480878722081 := rfl
  have hBridge19 : (q11EdgeS003G018082F02LogP1 * (q11EdgeS003G018082F02LogY ^ 2)) = q11EdgeS003G018082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 1 q11EdgeS003G018082F02LogP1 q11EdgeS003G018082F02LogP2 q11EdgeS003G018082F02LogP1_exact hBridge19
theorem q11EdgeS003G018082F02LogP3_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F02LogP3 := by
  have hBridge1 : q11EdgeS003G018082F02LogP3 = N3.frac (8179588179054741667919315954317048780205625807721073587960294110129) (770925488731262491184048607403310847133225774348883137858813251947033521) := rfl
  have hBridge2 : q11EdgeS003G018082F02LogP2 = N3.frac (405964096048723580966545646031023342290664481) (840765604510631406045191909911846272480878722081) := rfl
  have hBridge3 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt4 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge8 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge10 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge9.trans hBridge8
  have hInt11 : (840765604510631406045191909911846272480878722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (770925488731262491184048607403310847133225774348883137858813251947033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405964096048723580966545646031023342290664481 : Int) * (20148550718320252945809 : Int) * (770925488731262491184048607403310847133225774348883137858813251947033521 : Int) = (8179588179054741667919315954317048780205625807721073587960294110129 : Int) * 840765604510631406045191909911846272480878722081 * 916932715367180802852241 := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogP2 * (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (8179588179054741667919315954317048780205625807721073587960294110129) (770925488731262491184048607403310847133225774348883137858813251947033521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (770925488731262491184048607403310847133225774348883137858813251947033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (770925488731262491184048607403310847133225774348883137858813251947033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8179588179054741667919315954317048780205625807721073587960294110129 : Int) * 770925488731262491184048607403310847133225774348883137858813251947033521 = (8179588179054741667919315954317048780205625807721073587960294110129 : Int) * 770925488731262491184048607403310847133225774348883137858813251947033521 := rfl
  have hBridge19 : (q11EdgeS003G018082F02LogP2 * (q11EdgeS003G018082F02LogY ^ 2)) = q11EdgeS003G018082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 2 q11EdgeS003G018082F02LogP2 q11EdgeS003G018082F02LogP3 q11EdgeS003G018082F02LogP2_exact hBridge19
theorem q11EdgeS003G018082F02LogP4_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F02LogP4 := by
  have hBridge1 : q11EdgeS003G018082F02LogP4 = N3.frac (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361) (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561) := rfl
  have hBridge2 : q11EdgeS003G018082F02LogP3 = N3.frac (8179588179054741667919315954317048780205625807721073587960294110129) (770925488731262491184048607403310847133225774348883137858813251947033521) := rfl
  have hBridge3 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt4 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge8 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge10 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge9.trans hBridge8
  have hInt11 : (770925488731262491184048607403310847133225774348883137858813251947033521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8179588179054741667919315954317048780205625807721073587960294110129 : Int) * (20148550718320252945809 : Int) * (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 : Int) = (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361 : Int) * 770925488731262491184048607403310847133225774348883137858813251947033521 * 916932715367180802852241 := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogP3 * (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361) (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361 : Int) * 706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 = (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361 : Int) * 706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 := rfl
  have hBridge19 : (q11EdgeS003G018082F02LogP3 * (q11EdgeS003G018082F02LogY ^ 2)) = q11EdgeS003G018082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 3 q11EdgeS003G018082F02LogP3 q11EdgeS003G018082F02LogP4 q11EdgeS003G018082F02LogP3_exact hBridge19
theorem q11EdgeS003G018082F02LogP5_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F02LogP5 := by
  have hBridge1 : q11EdgeS003G018082F02LogP5 = N3.frac (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049) (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201) := rfl
  have hBridge2 : q11EdgeS003G018082F02LogP4 = N3.frac (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361) (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561) := rfl
  have hBridge3 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt4 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge8 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge10 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge9.trans hBridge8
  have hInt11 : (706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164806847280657265004307006209644287366155332998409769018105248881683183287116844514999361 : Int) * (20148550718320252945809 : Int) * (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 : Int) = (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049 : Int) * 706886801728127461310654487705583689073334259509381053158762327305914609516612209414255636970561 * 916932715367180802852241 := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogP4 * (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049) (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049 : Int) * 648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 = (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049 : Int) * 648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 := rfl
  have hBridge19 : (q11EdgeS003G018082F02LogP4 * (q11EdgeS003G018082F02LogY ^ 2)) = q11EdgeS003G018082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 4 q11EdgeS003G018082F02LogP4 q11EdgeS003G018082F02LogP5 q11EdgeS003G018082F02LogP4_exact hBridge19
theorem q11EdgeS003G018082F02LogP6_exact : (q11EdgeS003G018082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F02LogP6 := by
  have hBridge1 : q11EdgeS003G018082F02LogP6 = N3.frac (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641) (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441) := rfl
  have hBridge2 : q11EdgeS003G018082F02LogP5 = N3.frac (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049) (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201) := rfl
  have hBridge3 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hInt4 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge8 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge10 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge9.trans hBridge8
  have hInt11 : (648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3320619121160783162645570673161085348547203602039678011607374740595137867078127840052540382140404367246002628049 : Int) * (20148550718320252945809 : Int) * (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 : Int) = (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641 : Int) * 648167634565793868349822619832666134377217066763211196022701391097304321254881061031708457016236313782401076677349877201 * 916932715367180802852241 := rfl
  have hBridge15 : (q11EdgeS003G018082F02LogP5 * (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641) (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641 : Int) * 594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 = (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641 : Int) * 594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 := rfl
  have hBridge19 : (q11EdgeS003G018082F02LogP5 * (q11EdgeS003G018082F02LogY ^ 2)) = q11EdgeS003G018082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02LogY ^ 2) 5 q11EdgeS003G018082F02LogP5 q11EdgeS003G018082F02LogP6 q11EdgeS003G018082F02LogP5_exact hBridge19
def q11EdgeS003G018082F02LogPositive : QI := ⟨((3482223281409 : Rat) / 1099511627776), ((1741111640743 : Rat) / 549755813888)⟩
theorem q11EdgeS003G018082F02LogPositive_exact : logPos q11EdgeS003G018082F02LogArgument q11EdgeS003G018082F02LogK = q11EdgeS003G018082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082F02LogArgument q11EdgeS003G018082F02LogK q11EdgeS003G018082F02LogDown q11EdgeS003G018082F02LogUp q11EdgeS003G018082F02LogY q11EdgeS003G018082F02LogH0 q11EdgeS003G018082F02LogP6 q11EdgeS003G018082F02LogPositive
    q11EdgeS003G018082F02LogDown_exact q11EdgeS003G018082F02LogUp_exact q11EdgeS003G018082F02LogY_exact q11EdgeS003G018082F02LogH0_exact q11EdgeS003G018082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02LogDown = N3.frac (407810223191) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G018082F02LogUp = N3.frac (815620446383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082F02LogY = N3.frac (-141945590697) (957566037079) := rfl
  have hBridge7 : q11EdgeS003G018082F02LogH0 = N3.frac (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292) (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385) := rfl
  have hBridge8 : q11EdgeS003G018082F02LogP6 = N3.frac (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641) (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407810223191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407810223190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957566037079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957566037078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141945590697 : Int) * 1 < (0 : Int) * 957566037079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141945590696 rfl
  have hBridge16 : q11EdgeS003G018082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082F02LogY) = N3.frac (141945590697) (957566037079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141945590697) (957566037079))
  have hInt18 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141945590697 : Int) * (251396841558566669228039451153704977530354717500114001011200558492579685481101077082978280059344586095711934852044472985292 : Int) * (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) = (-35684673174390863984229872889232331175615312623494245038374918588365523346957367016506281647044763488024803571326234016011331933028524 : Int) * 957566037079 * 249544539307830639314681708635576461735228570703836310468740035572462163683129208497207755951250980806224414520779702722385 := rfl
  have hBridge22 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0) = N3.frac (-35684673174390863984229872889232331175615312623494245038374918588365523346957367016506281647044763488024803571326234016011331933028524) (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35684673174390863984229872889232331175615312623494245038374918588365523346957367016506281647044763488024803571326234016011331933028524 : Int) * (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) = (-71369346348781727968459745778464662351230625246988490076749837176731046693914734033012563294089526976049607142652468032022663866057048 : Int) * 1 * 238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) = N3.frac (-71369346348781727968459745778464662351230625246988490076749837176731046693914734033012563294089526976049607142652468032022663866057048) (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (569106497095799040733296632041330601429099570048902595940122223981295631239071224118295179998398651486912072267411937254644296863564064545474261881846254839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141945590697 : Int) * (66905662778932064640626157261602261106995776109624652137303085267832334274810571373540657194628559225199177005259546903394447980396641 : Int) * (569106497095799040733296632041330601429099570048902595940122223981295631239071224118295179998398651486912072267411937254644296863564064545474261881846254839 : Int) = (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * 957566037079 * 594326109175535930279061571968936422547277115539205056217470069419468660368677215260475743035173111290217362288805535021109629848846031897657441 := rfl
  have hBridge32 : ((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) = N3.frac (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777) (569106497095799040733296632041330601429099570048902595940122223981295631239071224118295179998398651486912072267411937254644296863564064545474261881846254839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957566037079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141945590697 : Int) * (-141945590697 : Int) * (916932715367180802852241 : Int) = (20148550718320252945809 : Int) * 957566037079 * 957566037079 := rfl
  have hBridge37 : (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) = N3.frac (20148550718320252945809) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082F02LogY ^ 2) = (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogY) := pow_two q11EdgeS003G018082F02LogY
  have hBridge39 : (q11EdgeS003G018082F02LogY ^ 2) = N3.frac (20148550718320252945809) (916932715367180802852241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 916932715367180802852241 - (20148550718320252945809 : Int) * 1) * (916932715367180802852241 : Int) = (896784164648860549906432 : Int) * 1 * 916932715367180802852241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2)) = N3.frac (896784164648860549906432) (916932715367180802852241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (569106497095799040733296632041330601429099570048902595940122223981295631239071224118295179998398651486912072267411937254644296863564064545474261881846254839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (916932715367180802852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (556601030850908304586660217296991837278399359388759370941560892356767105732925971704502805740618715949860448184503845882498940460888462480850645004979273728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (896784164648860549906432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * 916932715367180802852241 * (556601030850908304586660217296991837278399359388759370941560892356767105732925971704502805740618715949860448184503845882498940460888462480850645004979273728 : Int) = (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * 569106497095799040733296632041330601429099570048902595940122223981295631239071224118295179998398651486912072267411937254644296863564064545474261881846254839 * (896784164648860549906432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))) = N3.frac (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777) (556601030850908304586660217296991837278399359388759370941560892356767105732925971704502805740618715949860448184503845882498940460888462480850645004979273728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (556601030850908304586660217296991837278399359388759370941560892356767105732925971704502805740618715949860448184503845882498940460888462480850645004979273728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * (278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 : Int) = (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * 1 * 556601030850908304586660217296991837278399359388759370941560892356767105732925971704502805740618715949860448184503845882498940460888462480850645004979273728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2)))) = N3.frac (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777) (278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G018082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G018082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815620446383 : Int) * 549755813888 - (407810223191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G018082F02LogUp - q11EdgeS003G018082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815620446382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407810223191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (815620446382 : Int) = (1 : Int) * 1099511627776 * (407810223191 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082F02LogUp - q11EdgeS003G018082F02LogDown) / q11EdgeS003G018082F02LogDown) = N3.frac (1) (815620446382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71369346348781727968459745778464662351230625246988490076749837176731046693914734033012563294089526976049607142652468032022663866057048 : Int) * 278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 - (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * 238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415) * (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) = (-4571635689588577842684546651894705395141214769244275503516289677489908541109617055777713682183651806649893617164984759397981070152686396696254328144564549359 : Int) * 238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 * 278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) = N3.frac (-4571635689588577842684546651894705395141214769244275503516289677489908541109617055777713682183651806649893617164984759397981070152686396696254328144564549359) (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4571635689588577842684546651894705395141214769244275503516289677489908541109617055777713682183651806649893617164984759397981070152686396696254328144564549359 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520) * (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 : Int) = (924620612233791895588462343917366867094457665649837719714725119109126863473507707461980966386234185462206008536553393204193855861685529712635690215792753559554279257360909 : Int) * 15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogK : Rat) * L2.lo)) = N3.frac (924620612233791895588462343917366867094457665649837719714725119109126863473507707461980966386234185462206008536553393204193855861685529712635690215792753559554279257360909) (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71369346348781727968459745778464662351230625246988490076749837176731046693914734033012563294089526976049607142652468032022663866057048 : Int) * 278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 + (9496963824129798442247466916447348909503344558964631874582629986863019141394345681397307221837133734726945827489825861000902112967639883099648777 : Int) * 238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415) * (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) = (-4571635688543911822030268823247484034332006389198907602030180171285819242554684950224335657229948012247808906345020718374100225442587164269813941003603183889 : Int) * 238955375579704126961054780160417484656495506215129893597856076773392083220723870870585163903181979603128205029000002833053912153313415 * 278300515425454152293330108648495918639199679694379685470780446178383552866462985852251402870309357974930224092251922941249470230444231240425322502489636864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) = N3.frac (-4571635688543911822030268823247484034332006389198907602030180171285819242554684950224335657229948012247808906345020718374100225442587164269813941003603183889) (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815620446382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4571635688543911822030268823247484034332006389198907602030180171285819242554684950224335657229948012247808906345020718374100225442587164269813941003603183889 : Int) * 815620446382 + (1 : Int) * 15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520) * (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) = (-4571635688525145092461021257228668726511143070701879396440878271703743784260621696273829245804381103404892950912207466718882163842552898660610045132278368529 : Int) * 15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 * 815620446382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogUp - q11EdgeS003G018082F02LogDown) / q11EdgeS003G018082F02LogDown)) = N3.frac (-4571635688525145092461021257228668726511143070701879396440878271703743784260621696273829245804381103404892950912207466718882163842552898660610045132278368529) (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4571635688525145092461021257228668726511143070701879396440878271703743784260621696273829245804381103404892950912207466718882163842552898660610045132278368529 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520) * (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 : Int) = (924620612254075265612190867866189585915234366211756597978221352433218186760583894256318046643984658949189685485903986124920721972210713902327002763965863461385276031809011 : Int) * 15306528348399978376133155975667275525155982383190882700892924539811095407655464221873827157867014688621162325073855761768720862674432718223392737636930027520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogUp - q11EdgeS003G018082F02LogDown) / q11EdgeS003G018082F02LogDown)) + ((q11EdgeS003G018082F02LogK : Rat) * L2.hi)) = N3.frac (924620612254075265612190867866189585915234366211756597978221352433218186760583894256318046643984658949189685485903986124920721972210713902327002763965863461385276031809011) (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3482223281409 : Int) * 291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 ≤ (924620612233791895588462343917366867094457665649837719714725119109126863473507707461980966386234185462206008536553393204193855861685529712635690215792753559554279257360909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173851443238596383586531901058907608954000353587134801919867149960516073101637041632483725816369141956650026584092038100511059554370027123239179112350143287365484501008384 rfl
  have hInt115 : (924620612233791895588462343917366867094457665649837719714725119109126863473507707461980966386234185462206008536553393204193855861685529712635690215792753559554279257360909 : Int) * 1099511627776 < ((3482223281409 : Int)+1) * 291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118097415945668340689689488247490315949029705906709854087764619979118162426459428663876808047976688743674267030750486652462894888120220950784882808520256712634515498991615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogK : Rat) * L2.lo))) = N3.frac (3482223281409) 1099511627776 := root129_rdn_cert (3482223281409 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3482223281486 : Int)-1) * 291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 < (924620612254075265612190867866189585915234366211756597978221352433218186760583894256318046643984658949189685485903986124920721972210713902327002763965863461385276031809011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287539336807150450285573203254806559773675549615668688356198857999307258934903752143459895834239399654204040235198843153245716574825792305200956320542569613403638554689535 rfl
  have hInt119 : (924620612254075265612190867866189585915234366211756597978221352433218186760583894256318046643984658949189685485903986124920721972210713902327002763965863461385276031809011 : Int) * 1099511627776 ≤ (3482223281486 : Int) * 291948859184264724276221389306397924903030059493844656007631769939634235528096470296360533864345830700324293614842524752973954442490248074024061920870400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4409522377114273990648186051591365129354509878175967651432911940326976593192718152900638030106431046120253379643681599728237867664455768823105600327830386596361445310464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogUp - q11EdgeS003G018082F02LogDown) / q11EdgeS003G018082F02LogDown)) + ((q11EdgeS003G018082F02LogK : Rat) * L2.hi))) = N3.frac (3482223281486) 1099511627776 := root129_rup_cert (3482223281486 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082F02LogPositive.lo = N3.frac (3482223281409) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G018082F02LogPositive.hi = N3.frac (1741111640743) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3482223281409 : Int) * 1099511627776 = (3482223281409 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogK : Rat) * L2.lo))) = q11EdgeS003G018082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3482223281486 : Int) * 549755813888 = (1741111640743 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082F02LogY * q11EdgeS003G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F02LogY) * q11EdgeS003G018082F02LogP6) / ((1 : Rat) - (q11EdgeS003G018082F02LogY ^ 2))))) + ((q11EdgeS003G018082F02LogUp - q11EdgeS003G018082F02LogDown) / q11EdgeS003G018082F02LogDown)) + ((q11EdgeS003G018082F02LogK : Rat) * L2.hi))) = q11EdgeS003G018082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082F02LogValue : QI := ⟨((3482223281409 : Rat) / 1099511627776), ((1741111640743 : Rat) / 549755813888)⟩
theorem q11EdgeS003G018082F02LogValue_exact : logI q11EdgeS003G018082F02LogArgument = q11EdgeS003G018082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082F02LogArgument q11EdgeS003G018082F02LogK q11EdgeS003G018082F02LogPositive q11EdgeS003G018082F02LogValue q11EdgeS003G018082F02LogK_exact q11EdgeS003G018082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02LogArgument = N3.frac (614026745913131302213850573311591502952622201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (614026745913131302213850573311591502952622201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614026745913131302213850573311591502952622200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F02LogPositive.lo = N3.frac (3482223281409) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082F02LogPositive.hi = N3.frac (1741111640743) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G018082F02LogValue.lo = N3.frac (3482223281409) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082F02LogValue.hi = N3.frac (1741111640743) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3482223281409 : Int) * 1099511627776 = (3482223281409 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082F02LogPositive.lo = q11EdgeS003G018082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1741111640743 : Int) * 549755813888 = (1741111640743 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G018082F02LogPositive.hi = q11EdgeS003G018082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082F02AtanMagnitude : Rat := ((24734032178031487706101 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082F02AtanReduced : Rat := ((1501465327350000000000 : Rat) / 24734032178031487706101)
def q11EdgeS003G018082F02AtanRatio : Rat := ((1501465327350000000000 : Rat) / 24734032178031487706101)
def q11EdgeS003G018082F02AtanDown : Rat := ((16686306687 : Rat) / 274877906944)
def q11EdgeS003G018082F02AtanUp : Rat := ((66745226749 : Rat) / 1099511627776)
def q11EdgeS003G018082F02AtanIndex : Nat := 0
theorem q11EdgeS003G018082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082F02AtanArgument = q11EdgeS003G018082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082F02AtanArgument = N3.frac (24734032178031487706101) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (24734032178031487706101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24734032178031487706101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082F02AtanMagnitude = N3.frac (24734032178031487706101) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24734032178031487706101 : Int) * 1501465327350000000000 = (24734032178031487706101 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082F02AtanArgument = q11EdgeS003G018082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082F02AtanMagnitude = q11EdgeS003G018082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G018082F02AtanMagnitude = N3.frac (24734032178031487706101) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (24734032178031487706101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23232566850681487706100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (24734032178031487706101 : Int) = (1501465327350000000000 : Int) * 1 * (24734032178031487706101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082F02AtanMagnitude) = N3.frac (1501465327350000000000) (24734032178031487706101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082F02AtanReduced = N3.frac (1501465327350000000000) (24734032178031487706101) := rfl
  have hInt14 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 24734032178031487706101 = (1501465327350000000000 : Int) * 24734032178031487706101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082F02AtanMagnitude) = q11EdgeS003G018082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082F02AtanIndex_exact : atIdx q11EdgeS003G018082F02AtanReduced = q11EdgeS003G018082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G018082F02AtanReduced = N3.frac (1501465327350000000000) (24734032178031487706101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24734032178031487706101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24734032178031487706100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1501465327350000000000 : Int) * 8 < (1 : Int) * 24734032178031487706101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12722309559231487706100 rfl
  have hBridge13 : q11EdgeS003G018082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G018082F02AtanIndex]
theorem q11EdgeS003G018082F02AtanRatio_exact : (q11EdgeS003G018082F02AtanReduced - (q11EdgeS003G018082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082F02AtanReduced * ((q11EdgeS003G018082F02AtanIndex : Rat) / 4)) = q11EdgeS003G018082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G018082F02AtanReduced = N3.frac (1501465327350000000000) (24734032178031487706101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G018082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G018082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 1 - (0 : Int) * 24734032178031487706101) * (24734032178031487706101 : Int) = (1501465327350000000000 : Int) * 24734032178031487706101 * 1 := rfl
  have hBridge16 : (q11EdgeS003G018082F02AtanReduced - ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1501465327350000000000) (24734032178031487706101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24734032178031487706101 * 1 := rfl
  have hBridge22 : (q11EdgeS003G018082F02AtanReduced * ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082F02AtanReduced * ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1501465327350000000000 : Int) * 1 * (24734032178031487706101 : Int) = (1501465327350000000000 : Int) * 24734032178031487706101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F02AtanReduced - ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F02AtanReduced * ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1501465327350000000000) (24734032178031487706101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082F02AtanRatio = N3.frac (1501465327350000000000) (24734032178031487706101) := rfl
  have hInt35 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24734032178031487706101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1501465327350000000000 : Int) * 24734032178031487706101 = (1501465327350000000000 : Int) * 24734032178031487706101 := rfl
  have hBridge38 : ((q11EdgeS003G018082F02AtanReduced - ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F02AtanReduced * ((q11EdgeS003G018082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082F02AtanDown_exact : rdn q11EdgeS003G018082F02AtanRatio = q11EdgeS003G018082F02AtanDown := by
  have hBridge1 : q11EdgeS003G018082F02AtanRatio = N3.frac (1501465327350000000000) (24734032178031487706101) := rfl
  have hInt2 : 0 < (24734032178031487706101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66745226748 : Int) * 24734032178031487706101 ≤ (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8783241246114372010452 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 < ((66745226748 : Int)+1) * 24734032178031487706101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15950790931917115695648 rfl
  have hBridge5 : (rdn q11EdgeS003G018082F02AtanRatio) = N3.frac (66745226748) 1099511627776 := root129_rdn_cert (66745226748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66745226748 : Int) * 274877906944 = (16686306687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082F02AtanRatio) = q11EdgeS003G018082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082F02AtanUp_exact : rup q11EdgeS003G018082F02AtanRatio = q11EdgeS003G018082F02AtanUp := by
  have hBridge1 : q11EdgeS003G018082F02AtanRatio = N3.frac (1501465327350000000000) (24734032178031487706101) := rfl
  have hInt2 : 0 < (24734032178031487706101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66745226749 : Int)-1) * 24734032178031487706101 < (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8783241246114372010451 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 ≤ (66745226749 : Int) * 24734032178031487706101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15950790931917115695649 rfl
  have hBridge5 : (rup q11EdgeS003G018082F02AtanRatio) = N3.frac (66745226749) 1099511627776 := root129_rup_cert (66745226749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F02AtanUp = N3.frac (66745226749) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66745226749 : Int) * 1099511627776 = (66745226749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082F02AtanRatio) = q11EdgeS003G018082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082F02AtanH0 : Rat := ((946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G018082F02AtanH1 : Rat := ((12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G018082F02AtanH2 : Rat := ((33127477738647217921424532758911682328934878702205523694766244073693917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G018082F02AtanH3 : Rat := ((62619451172778035207399522543528435205073217031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G018082F02AtanH4 : Rat := ((828630605507383969366775 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G018082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F02AtanP1 : Rat := ((278432830852620915969 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G018082F02AtanP2 : Rat := ((77524841296604209827844150887816559208961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G018082F02AtanP3 : Rat := ((21585461023613680728942498723319728831962771864820249892798209 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G018082F02AtanP4 : Rat := ((6010101018063669501642567628315775963724469322123076650450225661938553014062699521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G018082F02AtanP5 : Rat := ((1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G018082F02AtanP6 : Rat := ((465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G018082F02AtanH6_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 6 0 = q11EdgeS003G018082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082F02AtanH5_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 5 1 = q11EdgeS003G018082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-278432830852620915969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH6)) = q11EdgeS003G018082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F02AtanDown ^ 2) 5 0 q11EdgeS003G018082F02AtanH6 q11EdgeS003G018082F02AtanH5 q11EdgeS003G018082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bd324fb3a4fe5e3b : q11EdgeS003G018082F02AtanH4 = N3.frac (828630605507383969366775) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanH4_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 4 2 = q11EdgeS003G018082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH4 = N3.frac (828630605507383969366775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bd324fb3a4fe5e3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-278432830852620915969 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-278432830852620915969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH5) = N3.frac (-278432830852620915969) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-278432830852620915969 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828630605507383969366775 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH5)) = N3.frac (828630605507383969366775) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828630605507383969366775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828630605507383969366775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH5)) = q11EdgeS003G018082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F02AtanDown ^ 2) 4 1 q11EdgeS003G018082F02AtanH5 q11EdgeS003G018082F02AtanH4 q11EdgeS003G018082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_186444d7ec3e5bd6 : q11EdgeS003G018082F02AtanH3 = N3.frac (62619451172778035207399522543528435205073217031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanH3_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 3 3 = q11EdgeS003G018082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH3 = N3.frac (62619451172778035207399522543528435205073217031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_186444d7ec3e5bd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F02AtanH4 = N3.frac (828630605507383969366775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bd324fb3a4fe5e3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-278432830852620915969 : Int) * (828630605507383969366775 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-25635329469171365595008587464192970823947775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH4) = N3.frac (-25635329469171365595008587464192970823947775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-25635329469171365595008587464192970823947775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62619451172778035207399522543528435205073217031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH4)) = N3.frac (62619451172778035207399522543528435205073217031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62619451172778035207399522543528435205073217031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62619451172778035207399522543528435205073217031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH4)) = q11EdgeS003G018082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F02AtanDown ^ 2) 3 2 q11EdgeS003G018082F02AtanH4 q11EdgeS003G018082F02AtanH3 q11EdgeS003G018082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f65578cd0810b95a : q11EdgeS003G018082F02AtanH2 = N3.frac (33127477738647217921424532758911682328934878702205523694766244073693917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanH2_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 2 4 = q11EdgeS003G018082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH2 = N3.frac (33127477738647217921424532758911682328934878702205523694766244073693917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f65578cd0810b95a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F02AtanH3 = N3.frac (62619451172778035207399522543528435205073217031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_186444d7ec3e5bd6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-278432830852620915969 : Int) * (62619451172778035207399522543528435205073217031 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-17435311056474061121045965659300532197216645272892320390680750668039 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH3) = N3.frac (-17435311056474061121045965659300532197216645272892320390680750668039) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-17435311056474061121045965659300532197216645272892320390680750668039 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33127477738647217921424532758911682328934878702205523694766244073693917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH3)) = N3.frac (33127477738647217921424532758911682328934878702205523694766244073693917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33127477738647217921424532758911682328934878702205523694766244073693917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33127477738647217921424532758911682328934878702205523694766244073693917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH3)) = q11EdgeS003G018082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F02AtanDown ^ 2) 2 3 q11EdgeS003G018082F02AtanH3 q11EdgeS003G018082F02AtanH2 q11EdgeS003G018082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e64e631ce896d8e : q11EdgeS003G018082F02AtanH1 = N3.frac (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanH1_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 1 5 = q11EdgeS003G018082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH1 = N3.frac (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8e64e631ce896d8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F02AtanH2 = N3.frac (33127477738647217921424532758911682328934878702205523694766244073693917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f65578cd0810b95a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-278432830852620915969 : Int) * (33127477738647217921424532758911682328934878702205523694766244073693917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-9223777405778725670756998022610024821117454397633018635192205119032254057549835449883460573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH2) = N3.frac (-9223777405778725670756998022610024821117454397633018635192205119032254057549835449883460573) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-9223777405778725670756998022610024821117454397633018635192205119032254057549835449883460573 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH2)) = N3.frac (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH2)) = q11EdgeS003G018082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F02AtanDown ^ 2) 1 4 q11EdgeS003G018082F02AtanH2 q11EdgeS003G018082F02AtanH1 q11EdgeS003G018082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c228605db53579a8 : q11EdgeS003G018082F02AtanH0 = N3.frac (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanH0_exact : hsum (-q11EdgeS003G018082F02AtanDown ^ 2) 0 6 = q11EdgeS003G018082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge8 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (-278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F02AtanH0 = N3.frac (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c228605db53579a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F02AtanH1 = N3.frac (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8e64e631ce896d8e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-278432830852620915969 : Int) * (12520470282003098114401354446533939397613692941789268248013048552665892044369504603740077454441 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1162036661408078505654852708259396005274691406324244730256163692280433895875449781404058451463610306810163762289443 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH1) = N3.frac (-1162036661408078505654852708259396005274691406324244730256163692280433895875449781404058451463610306810163762289443) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1162036661408078505654852708259396005274691406324244730256163692280433895875449781404058451463610306810163762289443 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH1)) = N3.frac (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F02AtanDown ^ 2)) * q11EdgeS003G018082F02AtanH1)) = q11EdgeS003G018082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F02AtanDown ^ 2) 0 5 q11EdgeS003G018082F02AtanH1 q11EdgeS003G018082F02AtanH0 q11EdgeS003G018082F02AtanH1_exact hBridge33
theorem q11EdgeS003G018082F02AtanP0_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b94e610bccc3b19 : q11EdgeS003G018082F02AtanP1 = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanP1_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP1 = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b94e610bccc3b19
  have hBridge2 : q11EdgeS003G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge10 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (278432830852620915969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02AtanP0 * (q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278432830852620915969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (278432830852620915969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F02AtanP0 * (q11EdgeS003G018082F02AtanDown ^ 2)) = q11EdgeS003G018082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02AtanDown ^ 2) 0 q11EdgeS003G018082F02AtanP0 q11EdgeS003G018082F02AtanP1 q11EdgeS003G018082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_183862777bffd8dd : q11EdgeS003G018082F02AtanP2 = N3.frac (77524841296604209827844150887816559208961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanP2_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP2 = N3.frac (77524841296604209827844150887816559208961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_183862777bffd8dd
  have hBridge2 : q11EdgeS003G018082F02AtanP1 = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b94e610bccc3b19
  have hBridge3 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge10 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278432830852620915969 : Int) * (278432830852620915969 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (77524841296604209827844150887816559208961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02AtanP1 * (q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (77524841296604209827844150887816559208961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77524841296604209827844150887816559208961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (77524841296604209827844150887816559208961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F02AtanP1 * (q11EdgeS003G018082F02AtanDown ^ 2)) = q11EdgeS003G018082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02AtanDown ^ 2) 1 q11EdgeS003G018082F02AtanP1 q11EdgeS003G018082F02AtanP2 q11EdgeS003G018082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b946ea6fda9eeb3 : q11EdgeS003G018082F02AtanP3 = N3.frac (21585461023613680728942498723319728831962771864820249892798209) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanP3_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP3 = N3.frac (21585461023613680728942498723319728831962771864820249892798209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b946ea6fda9eeb3
  have hBridge2 : q11EdgeS003G018082F02AtanP2 = N3.frac (77524841296604209827844150887816559208961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_183862777bffd8dd
  have hBridge3 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge10 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77524841296604209827844150887816559208961 : Int) * (278432830852620915969 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (21585461023613680728942498723319728831962771864820249892798209 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02AtanP2 * (q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (21585461023613680728942498723319728831962771864820249892798209) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21585461023613680728942498723319728831962771864820249892798209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (21585461023613680728942498723319728831962771864820249892798209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F02AtanP2 * (q11EdgeS003G018082F02AtanDown ^ 2)) = q11EdgeS003G018082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02AtanDown ^ 2) 2 q11EdgeS003G018082F02AtanP2 q11EdgeS003G018082F02AtanP3 q11EdgeS003G018082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5d80a90e41943ac : q11EdgeS003G018082F02AtanP4 = N3.frac (6010101018063669501642567628315775963724469322123076650450225661938553014062699521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanP4_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP4 = N3.frac (6010101018063669501642567628315775963724469322123076650450225661938553014062699521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a5d80a90e41943ac
  have hBridge2 : q11EdgeS003G018082F02AtanP3 = N3.frac (21585461023613680728942498723319728831962771864820249892798209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b946ea6fda9eeb3
  have hBridge3 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge10 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21585461023613680728942498723319728831962771864820249892798209 : Int) * (278432830852620915969 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6010101018063669501642567628315775963724469322123076650450225661938553014062699521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02AtanP3 * (q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (6010101018063669501642567628315775963724469322123076650450225661938553014062699521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6010101018063669501642567628315775963724469322123076650450225661938553014062699521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6010101018063669501642567628315775963724469322123076650450225661938553014062699521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F02AtanP3 * (q11EdgeS003G018082F02AtanDown ^ 2)) = q11EdgeS003G018082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02AtanDown ^ 2) 3 q11EdgeS003G018082F02AtanP3 q11EdgeS003G018082F02AtanP4 q11EdgeS003G018082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2a8b9031380ab75a : q11EdgeS003G018082F02AtanP5 = N3.frac (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanP5_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP5 = N3.frac (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2a8b9031380ab75a
  have hBridge2 : q11EdgeS003G018082F02AtanP4 = N3.frac (6010101018063669501642567628315775963724469322123076650450225661938553014062699521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a5d80a90e41943ac
  have hBridge3 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge10 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6010101018063669501642567628315775963724469322123076650450225661938553014062699521 : Int) * (278432830852620915969 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02AtanP4 * (q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F02AtanP4 * (q11EdgeS003G018082F02AtanDown ^ 2)) = q11EdgeS003G018082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02AtanDown ^ 2) 4 q11EdgeS003G018082F02AtanP4 q11EdgeS003G018082F02AtanP5 q11EdgeS003G018082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b910df7685acf94 : q11EdgeS003G018082F02AtanP6 = N3.frac (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanP6_exact : (q11EdgeS003G018082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G018082F02AtanP6 = N3.frac (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9b910df7685acf94
  have hBridge2 : q11EdgeS003G018082F02AtanP5 = N3.frac (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2a8b9031380ab75a
  have hBridge3 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16686306687 : Int) * (16686306687 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278432830852620915969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F02AtanDown ^ 2) = (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanDown) := pow_two q11EdgeS003G018082F02AtanDown
  have hBridge10 : (q11EdgeS003G018082F02AtanDown ^ 2) = N3.frac (278432830852620915969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1673409440169686454614695058470125396521406176570660590258795234651442441935305636116279033591837550849 : Int) * (278432830852620915969 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F02AtanP5 * (q11EdgeS003G018082F02AtanDown ^ 2)) = N3.frac (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F02AtanP5 * (q11EdgeS003G018082F02AtanDown ^ 2)) = q11EdgeS003G018082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F02AtanDown ^ 2) 5 q11EdgeS003G018082F02AtanP5 q11EdgeS003G018082F02AtanP6 q11EdgeS003G018082F02AtanP5_exact hBridge19
def q11EdgeS003G018082F02AtanSeries : QI := ⟨((15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Rat) / (5005 * 2 ^ 494)), ((15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G018082F02AtanShifted : QI := ⟨((15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Rat) / (5005 * 2 ^ 494)), ((15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G018082F02AtanPositive : QI := ⟨((7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS003G018082F02AtanValue : QI := ⟨((1660445404639 : Rat) / 1099511627776), ((1660445404641 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4439b7453c4d68aa : q11EdgeS003G018082F02AtanSeries.lo = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a31221a38fca784 : q11EdgeS003G018082F02AtanSeries.hi = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanSeries_exact : atser q11EdgeS003G018082F02AtanRatio = q11EdgeS003G018082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082F02AtanRatio q11EdgeS003G018082F02AtanDown q11EdgeS003G018082F02AtanUp q11EdgeS003G018082F02AtanH0 q11EdgeS003G018082F02AtanP6 q11EdgeS003G018082F02AtanSeries
    q11EdgeS003G018082F02AtanDown_exact q11EdgeS003G018082F02AtanUp_exact q11EdgeS003G018082F02AtanH0_exact q11EdgeS003G018082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02AtanDown = N3.frac (16686306687) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G018082F02AtanUp = N3.frac (66745226749) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082F02AtanH0 = N3.frac (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c228605db53579a8
  have hBridge7 : q11EdgeS003G018082F02AtanP6 = N3.frac (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9b910df7685acf94
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16686306687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16686306687 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16686306687 : Int) * (946948737439334077539809549701446311179456534789250565717249646347382246230776180555751723306704672300099322254468317 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (15801077049780167474879500597889702435805248433479719850446275725094709500225681126807759356924439925335290991698902593586735779 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanH0) = N3.frac (15801077049780167474879500597889702435805248433479719850446275725094709500225681126807759356924439925335290991698902593586735779) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16686306687 : Int) * (465932127601945369439685672437965932328743604726419383698797569292379374417082968468768168898070431596218625356723993607681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) = N3.frac (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) / (13 : Rat)) = N3.frac (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15801077049780167474879500597889702435805248433479719850446275725094709500225681126807759356924439925335290991698902593586735779 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanH0) - ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) / (13 : Rat))) = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15801077049780167474879500597889702435805248433479719850446275725094709500225681126807759356924439925335290991698902593586735779 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7774686376492478292290112479179722529295303893854936567779664674342775813476648263794216447336618064140958932203851334949192724862847 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15520643143849511984148772591468751418514522964254413048700031304867920538099390850228797908339222996193539673116577036986335561493426425796224230266367 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanH0) + ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) / (13 : Rat))) = N3.frac (15520643143849511984148772591468751418514522964254413048700031304867920538099390850228797908339222996193539673116577036986335561493426425796224230266367) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66745226749 : Int) * 274877906944 - (16686306687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G018082F02AtanUp - q11EdgeS003G018082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15520643143849511984148772591468751418514522964254413048700031304867920538099390850228797908339222996193539673116577036986335561493426425796224230266367 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanH0) + ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F02AtanUp - q11EdgeS003G018082F02AtanDown)) = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082F02AtanSeries.lo = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4439b7453c4d68aa
  have hBridge52 : q11EdgeS003G018082F02AtanSeries.hi = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a31221a38fca784
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanH0) - ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) / (13 : Rat))) = q11EdgeS003G018082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanH0) + ((q11EdgeS003G018082F02AtanDown * q11EdgeS003G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F02AtanUp - q11EdgeS003G018082F02AtanDown)) = q11EdgeS003G018082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba00f48946d8c23f : q11EdgeS003G018082F02AtanShifted.lo = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdfb0c48196ef16c : q11EdgeS003G018082F02AtanShifted.hi = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanShifted_exact : atanS q11EdgeS003G018082F02AtanReduced = q11EdgeS003G018082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082F02AtanReduced q11EdgeS003G018082F02AtanRatio q11EdgeS003G018082F02AtanIndex q11EdgeS003G018082F02AtanSeries q11EdgeS003G018082F02AtanShifted
    q11EdgeS003G018082F02AtanIndex_exact q11EdgeS003G018082F02AtanRatio_exact q11EdgeS003G018082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02AtanSeries.lo = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4439b7453c4d68aa
  have hBridge5 : q11EdgeS003G018082F02AtanSeries.hi = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a31221a38fca784
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G018082F02AtanSeries.lo) = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G018082F02AtanSeries.hi) = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G018082F02AtanShifted.lo = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba00f48946d8c23f
  have hBridge17 : q11EdgeS003G018082F02AtanShifted.hi = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fdfb0c48196ef16c
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G018082F02AtanSeries.lo) = q11EdgeS003G018082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G018082F02AtanSeries.hi) = q11EdgeS003G018082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G018082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a95cfa9fdb018507 : q11EdgeS003G018082F02AtanPositive.lo = N3.frac (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2213019b1746878a : q11EdgeS003G018082F02AtanPositive.hi = N3.frac (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F02AtanPositive_exact : atanP q11EdgeS003G018082F02AtanMagnitude = q11EdgeS003G018082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082F02AtanMagnitude q11EdgeS003G018082F02AtanReduced q11EdgeS003G018082F02AtanShifted q11EdgeS003G018082F02AtanPositive
    q11EdgeS003G018082F02AtanReduced_exact q11EdgeS003G018082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02AtanMagnitude = N3.frac (24734032178031487706101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (24734032178031487706101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23232566850681487706100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082F02AtanShifted.lo = N3.frac (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba00f48946d8c23f
  have hBridge24 : q11EdgeS003G018082F02AtanShifted.hi = N3.frac (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fdfb0c48196ef16c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (15520643144082332964315141390649510820657208576698571449355393025937287478700933226997281531139068513558172418437000487907254743609096229389902076876287 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F02AtanShifted.hi) = N3.frac (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (15520643143849505997640262692260466355127913995868065491316033036566763347757591606291421531320059874646875223920667648447957764527898514917826085874177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F02AtanShifted.lo) = N3.frac (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082F02AtanPositive.lo = N3.frac (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a95cfa9fdb018507
  have hBridge46 : q11EdgeS003G018082F02AtanPositive.hi = N3.frac (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2213019b1746878a
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F02AtanShifted.hi) = q11EdgeS003G018082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F02AtanShifted.lo) = q11EdgeS003G018082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082F02AtanValue_exact : atanI q11EdgeS003G018082F02AtanArgument = q11EdgeS003G018082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082F02AtanArgument q11EdgeS003G018082F02AtanMagnitude q11EdgeS003G018082F02AtanPositive q11EdgeS003G018082F02AtanValue
    q11EdgeS003G018082F02AtanMagnitude_exact q11EdgeS003G018082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02AtanArgument = N3.frac (24734032178031487706101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (24734032178031487706101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24734032178031487706101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F02AtanPositive.lo = N3.frac (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a95cfa9fdb018507
  have hBridge10 : q11EdgeS003G018082F02AtanPositive.hi = N3.frac (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2213019b1746878a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1660445404639 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1300560404073399139603184355078507476165853399166578937784211656807532051065983293886310988225262315752046419219165385795325593198838839455589241645709442032894738432 rfl
  have hInt13 : (7373552830140244481043158797344892102367208268878886713718345326972878441350833541397771084145134357977485025821752636401776254914816271130987476094080611382419837757 : Int) * 1099511627776 < ((1660445404639 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3582049437905207459792095062144866698919063383345352502856438525356525934181806371333105276097480595390120390237909660327086006262047994281280236754290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS003G018082F02AtanPositive.lo) = N3.frac (1660445404639) 1099511627776 := root129_rdn_cert (1660445404639 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1660445404641 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1300685977098776136792798120939243235267612873009936674253267239406951741614522320278471822560919090283184741374969902503178560552598365928806703478469607343075098623 rfl
  have hInt17 : (7373552830144685303033263960400401370439740363994149892692359998573321935890450015970125874189991482552347999067582294092925950410030985092832672957849851154131528899 : Int) * 1099511627776 ≤ (1660445404641 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3581923864879830462602481296284130939817303909501994766387382942757106243633267344940944441761823820858982068082105143619233038908288467808062774921530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS003G018082F02AtanPositive.hi) = N3.frac (1660445404641) 1099511627776 := root129_rup_cert (1660445404641 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082F02AtanValue.lo = N3.frac (1660445404639) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082F02AtanValue.hi = N3.frac (1660445404641) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660445404639 : Int) * 1099511627776 = (1660445404639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082F02AtanPositive.lo) = q11EdgeS003G018082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660445404641 : Int) * 1099511627776 = (1660445404641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082F02AtanPositive.hi) = q11EdgeS003G018082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082F02 : EV := ⟨⟨((3610407854421 : Rat) / 1099511627776), ((1805203927305 : Rat) / 549755813888)⟩, ⟨((3482223281409 : Rat) / 2199023255552), ((1741111640743 : Rat) / 1099511627776)⟩, ⟨((1660445404639 : Rat) / 1099511627776), ((1660445404641 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082F02AtU_exact : edge q11EdgeS003G018082F02U q11EdgeS003G018082Y = q11EdgeS003G018082F02 := by
  refine q11Edge082_exact q11EdgeS003G018082F02U q11EdgeS003G018082Y q11EdgeS003G018082F02LogArgument q11EdgeS003G018082F02AtanArgument q11EdgeS003G018082F02LogValue q11EdgeS003G018082F02AtanValue q11EdgeS003G018082F02
    q11EdgeS003G018082F02LogArgument_exact q11EdgeS003G018082F02AtanArgument_exact q11EdgeS003G018082F02LogValue_exact q11EdgeS003G018082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F02U = N3.frac (24734032178031487706101) (5085978456903348245000) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (5085978456903348245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5085978456903348244999 rfl
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (24734032178031487706101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24734032178031487706101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082F02LogValue.lo = N3.frac (3482223281409) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082F02LogValue.hi = N3.frac (1741111640743) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3482223281409 : Int) * (2199023255552 : Int) = (3482223281409 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) = N3.frac (3482223281409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1741111640743 : Int) * (1099511627776 : Int) = (1741111640743 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) = N3.frac (1741111640743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082F02AtanValue.lo = N3.frac (1660445404639) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082F02AtanValue.hi = N3.frac (1660445404641) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3482223281409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1283200025857 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) - (1 : Rat)) = N3.frac (1283200025857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24734032178031487706101 : Int) * (1283200025857 : Int) * (11184184903966938186329085706240000 : Int) = (31738710730397875051828980816653557 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) - (1 : Rat))) = N3.frac (31738710730397875051828980816653557) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1660445404639 : Int) * (8737644456224170458069598208 : Int) = (3895470629723592724338515625 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.lo) = N3.frac (3895470629723592724338515625) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31738710730397875051828980816653557 : Int) * 8737644456224170458069598208 + (3895470629723592724338515625 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (36724913136444073738982280816653557 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.lo)) = N3.frac (36724913136444073738982280816653557) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1741111640743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (641600012967 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) - (1 : Rat)) = N3.frac (641600012967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24734032178031487706101 : Int) * (641600012967 : Int) * (5592092451983469093164542853120000 : Int) = (15869355366151197764768702685011667 : Int) * 5085978456903348245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) - (1 : Rat))) = N3.frac (15869355366151197764768702685011667) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1660445404641 : Int) * (8737644456224170458069598208 : Int) = (3895470629728284803486484375 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.hi) = N3.frac (3895470629728284803486484375) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15869355366151197764768702685011667 : Int) * 8737644456224170458069598208 + (3895470629728284803486484375 : Int) * 5592092451983469093164542853120000) * (5592092451983469093164542853120000 : Int) = (18362456569177300039000052685011667 : Int) * 5592092451983469093164542853120000 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.hi)) = N3.frac (18362456569177300039000052685011667) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3610407854421 : Int) * 11184184903966938186329085706240000 ≤ (36724913136444073738982280816653557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4817876311854687447313174843359232 rfl
  have hInt80 : (36724913136444073738982280816653557 : Int) * 1099511627776 < ((3610407854421 : Int)+1) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6366308592112250739015910862880767 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.lo))) = N3.frac (3610407854421) 1099511627776 := root129_rdn_cert (3610407854421 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5592092451983469093164542853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3610407854610 : Int)-1) * 5592092451983469093164542853120000 < (18362456569177300039000052685011667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1418519644240302085714378691182591 rfl
  have hInt84 : (18362456569177300039000052685011667 : Int) * 1099511627776 ≤ (3610407854610 : Int) * 5592092451983469093164542853120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4173572807743167007450164161937408 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.hi))) = N3.frac (3610407854610) 1099511627776 := root129_rup_cert (3610407854610 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082F02.g.lo = N3.frac (3610407854421) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3610407854421 : Int) * 1099511627776 = (3610407854421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.lo))) = q11EdgeS003G018082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082F02.g.hi = N3.frac (1805203927305) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3610407854610 : Int) * 549755813888 = (1805203927305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F02AtanValue.hi))) = q11EdgeS003G018082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082F02.l.lo = N3.frac (3482223281409) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3482223281409 : Int) * 2199023255552 = (3482223281409 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.lo) = q11EdgeS003G018082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082F02.l.hi = N3.frac (1741111640743) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1741111640743 : Int) * 1099511627776 = (1741111640743 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F02LogValue.hi) = q11EdgeS003G018082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082F02.a.lo = N3.frac (1660445404639) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660445404639 : Int) * 1099511627776 = (1660445404639 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082F02AtanValue.lo = q11EdgeS003G018082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082F02.a.hi = N3.frac (1660445404641) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660445404641 : Int) * 1099511627776 = (1660445404641 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082F02AtanValue.hi = q11EdgeS003G018082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082F02_exact : edge (q11EdgeS003G018082X + frequencyEdge 2) q11EdgeS003G018082Y = q11EdgeS003G018082F02 := by
  rw [q11EdgeS003G018082F02U_exact]
  exact q11EdgeS003G018082F02AtU_exact

end Li2Lean.P0.Q11Data
end
