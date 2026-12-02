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
def q11EdgeS003G018082F01U : Rat := ((19648053721128139461101 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082F01LogArgument : Rat := ((388300413157571570530023795335133254692132201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082F01AtanArgument : Rat := ((19648053721128139461101 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082F01U_exact : q11EdgeS003G018082X + frequencyEdge 1 = q11EdgeS003G018082F01U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 2 + (3 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (19648053721128139461101 : Int) * 5085978456903348245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G018082X + frequencyEdge 1) = N3.frac (19648053721128139461101) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082F01U = N3.frac (19648053721128139461101) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19648053721128139461101 : Int) * 5085978456903348245000 = (19648053721128139461101 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X + frequencyEdge 1) = q11EdgeS003G018082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082F01LogArgument_exact : q11EdgeS003G018082F01U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082F01LogArgument := by
  have hBridge1 : q11EdgeS003G018082F01U = N3.frac (19648053721128139461101) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19648053721128139461101 : Int) * (19648053721128139461101 : Int) * (25867176864084963361486857491744580025000000 : Int) = (386046015028337327872001295335133254692132201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082F01U * q11EdgeS003G018082F01U) = N3.frac (386046015028337327872001295335133254692132201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01U ^ 2) = (q11EdgeS003G018082F01U * q11EdgeS003G018082F01U) := pow_two q11EdgeS003G018082F01U
  have hBridge8 : (q11EdgeS003G018082F01U ^ 2) = N3.frac (386046015028337327872001295335133254692132201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((386046015028337327872001295335133254692132201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (388300413157571570530023795335133254692132201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082F01U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (388300413157571570530023795335133254692132201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082F01LogArgument = N3.frac (388300413157571570530023795335133254692132201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388300413157571570530023795335133254692132201 : Int) * 25867176864084963361486857491744580025000000 = (388300413157571570530023795335133254692132201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082F01U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082F01AtanArgument_exact : q11EdgeS003G018082F01U / q11EdgeS003G018082Y = q11EdgeS003G018082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G018082F01U = N3.frac (19648053721128139461101) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19648053721128139461101 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (19648053721128139461101 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082F01U / q11EdgeS003G018082Y) = N3.frac (19648053721128139461101) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082F01AtanArgument = N3.frac (19648053721128139461101) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19648053721128139461101 : Int) * 1501465327350000000000 = (19648053721128139461101 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082F01U / q11EdgeS003G018082Y) = q11EdgeS003G018082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082F01LogK : Int := 4
def q11EdgeS003G018082F01LogDown : Rat := ((257892476523 : Rat) / 274877906944)
def q11EdgeS003G018082F01LogUp : Rat := ((1031569906093 : Rat) / 1099511627776)
def q11EdgeS003G018082F01LogY : Rat := ((-16985430421 : Rat) / 532770383467)
theorem q11EdgeS003G018082F01LogK_exact : logRed q11EdgeS003G018082F01LogArgument = q11EdgeS003G018082F01LogK := by
  have hBridge1 : q11EdgeS003G018082F01LogArgument = N3.frac (388300413157571570530023795335133254692132201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4083878719375185538125232890030026136707801 : Int) * 388300413157571570530023795335133254692132201 + (-61304401417711286966571268453971505911588448 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082F01LogArgument.num = (388300413157571570530023795335133254692132201 : Int) ∧ q11EdgeS003G018082F01LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (4083878719375185538125232890030026136707801) (-61304401417711286966571268453971505911588448) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 388300413157571570530023795335133254692132201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (388300413157571570530023795335133254692132201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 388300413157571570530023795335133254692132201 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (388300413157571570530023795335133254692132201 : Int) * 1 * (413874829825359413783789719867913280400000000 : Int) = (388300413157571570530023795335133254692132201 : Int) * 25867176864084963361486857491744580025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082F01LogArgument / pow2z (4 : Int)) = N3.frac (388300413157571570530023795335133254692132201) (413874829825359413783789719867913280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (413874829825359413783789719867913280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413874829825359413783789719867913280399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (388300413157571570530023795335133254692132201 : Int) * 3 ≤ (4 : Int) * 413874829825359413783789719867913280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490598079828722943545087493466253357523603397 rfl
  have hBridge42 : (q11EdgeS003G018082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (413874829825359413783789719867913280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413874829825359413783789719867913280399999999 rfl
  have hInt45 : (2 : Int) * 413874829825359413783789719867913280400000000 ≤ (388300413157571570530023795335133254692132201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337151579821995884022491946269573203276396603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G018082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 388300413157571570530023795335133254692132201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G018082F01LogDown_exact : rdn (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK) = q11EdgeS003G018082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogArgument = N3.frac (388300413157571570530023795335133254692132201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (413874829825359413783789719867913280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388300413157571570530023795335133254692132201 : Int) * 1 * (413874829825359413783789719867913280400000000 : Int) = (388300413157571570530023795335133254692132201 : Int) * 25867176864084963361486857491744580025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK) = N3.frac (388300413157571570530023795335133254692132201) (413874829825359413783789719867913280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (413874829825359413783789719867913280400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1031569906092 : Int) * 413874829825359413783789719867913280400000000 ≤ (388300413157571570530023795335133254692132201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186354255595122572927551002187401864895614976 rfl
  have hInt18 : (388300413157571570530023795335133254692132201 : Int) * 1099511627776 < ((1031569906092 : Int)+1) * 413874829825359413783789719867913280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227520574230236840856238717680511415504385023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK)) = N3.frac (1031569906092) 1099511627776 := root129_rdn_cert (1031569906092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F01LogDown = N3.frac (257892476523) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1031569906092 : Int) * 274877906944 = (257892476523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK)) = q11EdgeS003G018082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F01LogUp_exact : rup (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK) = q11EdgeS003G018082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogArgument = N3.frac (388300413157571570530023795335133254692132201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (413874829825359413783789719867913280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388300413157571570530023795335133254692132201 : Int) * 1 * (413874829825359413783789719867913280400000000 : Int) = (388300413157571570530023795335133254692132201 : Int) * 25867176864084963361486857491744580025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK) = N3.frac (388300413157571570530023795335133254692132201) (413874829825359413783789719867913280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (413874829825359413783789719867913280400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1031569906093 : Int)-1) * 413874829825359413783789719867913280400000000 < (388300413157571570530023795335133254692132201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186354255595122572927551002187401864895614975 rfl
  have hInt18 : (388300413157571570530023795335133254692132201 : Int) * 1099511627776 ≤ (1031569906093 : Int) * 413874829825359413783789719867913280400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227520574230236840856238717680511415504385024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK)) = N3.frac (1031569906093) 1099511627776 := root129_rup_cert (1031569906093 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F01LogUp = N3.frac (1031569906093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1031569906093 : Int) * 1099511627776 = (1031569906093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082F01LogArgument / pow2z q11EdgeS003G018082F01LogK)) = q11EdgeS003G018082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F01LogY_exact : logCoordinate q11EdgeS003G018082F01LogDown = q11EdgeS003G018082F01LogY := by
  have hBridge1 : q11EdgeS003G018082F01LogDown = N3.frac (257892476523) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((257892476523 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-16985430421 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082F01LogDown - (1 : Rat)) = N3.frac (-16985430421) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((257892476523 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (532770383467 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082F01LogDown + (1 : Rat)) = N3.frac (532770383467) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16985430421 : Int) * 274877906944 * (532770383467 : Int) = (-16985430421 : Int) * 274877906944 * (532770383467 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082F01LogDown - (1 : Rat)) / (q11EdgeS003G018082F01LogDown + (1 : Rat))) = N3.frac (-16985430421) (532770383467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082F01LogDown = ((q11EdgeS003G018082F01LogDown - (1 : Rat)) / (q11EdgeS003G018082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082F01LogDown = N3.frac (-16985430421) (532770383467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt23 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16985430421 : Int) * 532770383467 = (-16985430421 : Int) * 532770383467 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082F01LogDown = q11EdgeS003G018082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082F01LogH0 : Rat := ((912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356 : Rat) / 912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255)
def q11EdgeS003G018082F01LogH1 : Rat := ((1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461 : Rat) / 3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295)
def q11EdgeS003G018082F01LogH2 : Rat := ((2265640923387890430423778413548844284547999005087246740792034822543556256 : Rat) / 11319979652003507054954326472107040334522151562045726562699731808082859655)
def q11EdgeS003G018082F01LogH3 : Rat := ((1140357263769612915560630297486726290618400608265 : Rat) / 7976190037860944039592064085695749051623537464179)
def q11EdgeS003G018082F01LogH4 : Rat := ((3124883640114596186476148 : Rat) / 28100583868457848467068811)
def q11EdgeS003G018082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F01LogP1 : Rat := ((288504846586632237241 : Rat) / 283844281499574226940089)
def q11EdgeS003G018082F01LogP2 : Rat := ((83235046503976202871837721542380907292081 : Rat) / 80567576140009535753455192784805545975995327921)
def q11EdgeS003G018082F01LogP3 : Rat := ((24013714322260854344690535083505737913144998767082888072588521 : Rat) / 22868645761623246575665306004256647140448791034435811237777235975924969)
def q11EdgeS003G018082F01LogP4 : Rat := ((6928072966519081111877502775346263622582631034416283661781409369782964480245310561 : Rat) / 6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241)
def q11EdgeS003G018082F01LogP5 : Rat := ((1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201 : Rat) / 1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449)
def q11EdgeS003G018082F01LogP6 : Rat := ((576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441 : Rat) / 522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961)
theorem q11EdgeS003G018082F01LogH6_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 6 0 = q11EdgeS003G018082F01LogH6 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082F01LogH5_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 5 1 = q11EdgeS003G018082F01LogH5 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288504846586632237241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 283844281499574226940089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH6)) = q11EdgeS003G018082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 5 0 q11EdgeS003G018082F01LogH6 q11EdgeS003G018082F01LogH5 q11EdgeS003G018082F01LogH6_exact hBridge32
theorem q11EdgeS003G018082F01LogH4_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 4 2 = q11EdgeS003G018082F01LogH4 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH4 = N3.frac (3124883640114596186476148) (28100583868457848467068811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3122287096495316496340979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288504846586632237241 : Int) * (1 : Int) * (3122287096495316496340979 : Int) = (288504846586632237241 : Int) * 283844281499574226940089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH5) = N3.frac (288504846586632237241) (3122287096495316496340979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3122287096495316496340979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28100583868457848467068811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3122287096495316496340979 + (288504846586632237241 : Int) * 9) * (28100583868457848467068811 : Int) = (3124883640114596186476148 : Int) * 9 * 3122287096495316496340979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH5)) = N3.frac (3124883640114596186476148) (28100583868457848467068811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28100583868457848467068811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28100583868457848467068811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3124883640114596186476148 : Int) * 28100583868457848467068811 = (3124883640114596186476148 : Int) * 28100583868457848467068811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH5)) = q11EdgeS003G018082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 4 1 q11EdgeS003G018082F01LogH5 q11EdgeS003G018082F01LogH4 q11EdgeS003G018082F01LogH5_exact hBridge32
theorem q11EdgeS003G018082F01LogH3_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 3 3 = q11EdgeS003G018082F01LogH3 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH3 = N3.frac (1140357263769612915560630297486726290618400608265) (7976190037860944039592064085695749051623537464179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F01LogH4 = N3.frac (3124883640114596186476148) (28100583868457848467068811) := rfl
  have hInt19 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28100583868457848467068811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7976190037860944039592064085695749051623537464179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288504846586632237241 : Int) * (3124883640114596186476148 : Int) * (7976190037860944039592064085695749051623537464179 : Int) = (901544075192338476049713815904997529323827668 : Int) * 283844281499574226940089 * 28100583868457848467068811 := rfl
  have hBridge23 : ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH4) = N3.frac (901544075192338476049713815904997529323827668) (7976190037860944039592064085695749051623537464179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7976190037860944039592064085695749051623537464179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7976190037860944039592064085695749051623537464179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7976190037860944039592064085695749051623537464179 + (901544075192338476049713815904997529323827668 : Int) * 7) * (7976190037860944039592064085695749051623537464179 : Int) = (1140357263769612915560630297486726290618400608265 : Int) * 7 * 7976190037860944039592064085695749051623537464179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH4)) = N3.frac (1140357263769612915560630297486726290618400608265) (7976190037860944039592064085695749051623537464179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7976190037860944039592064085695749051623537464179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7976190037860944039592064085695749051623537464179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1140357263769612915560630297486726290618400608265 : Int) * 7976190037860944039592064085695749051623537464179 = (1140357263769612915560630297486726290618400608265 : Int) * 7976190037860944039592064085695749051623537464179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH4)) = q11EdgeS003G018082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 3 2 q11EdgeS003G018082F01LogH4 q11EdgeS003G018082F01LogH3 q11EdgeS003G018082F01LogH4_exact hBridge32
theorem q11EdgeS003G018082F01LogH2_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 2 4 = q11EdgeS003G018082F01LogH2 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH2 = N3.frac (2265640923387890430423778413548844284547999005087246740792034822543556256) (11319979652003507054954326472107040334522151562045726562699731808082859655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F01LogH3 = N3.frac (1140357263769612915560630297486726290618400608265) (7976190037860944039592064085695749051623537464179) := rfl
  have hInt19 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7976190037860944039592064085695749051623537464179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2263995930400701410990865294421408066904430312409145312539946361616571931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288504846586632237241 : Int) * (1140357263769612915560630297486726290618400608265 : Int) * (2263995930400701410990865294421408066904430312409145312539946361616571931 : Int) = (328998597437803886582623825487243528713738535620285650417692185396865 : Int) * 283844281499574226940089 * 7976190037860944039592064085695749051623537464179 := rfl
  have hBridge23 : ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH3) = N3.frac (328998597437803886582623825487243528713738535620285650417692185396865) (2263995930400701410990865294421408066904430312409145312539946361616571931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2263995930400701410990865294421408066904430312409145312539946361616571931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11319979652003507054954326472107040334522151562045726562699731808082859655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2263995930400701410990865294421408066904430312409145312539946361616571931 + (328998597437803886582623825487243528713738535620285650417692185396865 : Int) * 5) * (11319979652003507054954326472107040334522151562045726562699731808082859655 : Int) = (2265640923387890430423778413548844284547999005087246740792034822543556256 : Int) * 5 * 2263995930400701410990865294421408066904430312409145312539946361616571931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH3)) = N3.frac (2265640923387890430423778413548844284547999005087246740792034822543556256) (11319979652003507054954326472107040334522151562045726562699731808082859655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11319979652003507054954326472107040334522151562045726562699731808082859655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11319979652003507054954326472107040334522151562045726562699731808082859655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2265640923387890430423778413548844284547999005087246740792034822543556256 : Int) * 11319979652003507054954326472107040334522151562045726562699731808082859655 = (2265640923387890430423778413548844284547999005087246740792034822543556256 : Int) * 11319979652003507054954326472107040334522151562045726562699731808082859655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH3)) = q11EdgeS003G018082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 2 3 q11EdgeS003G018082F01LogH3 q11EdgeS003G018082F01LogH2 q11EdgeS003G018082F01LogH3_exact hBridge32
theorem q11EdgeS003G018082F01LogH1_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 1 5 = q11EdgeS003G018082F01LogH1 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH1 = N3.frac (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461) (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F01LogH2 = N3.frac (2265640923387890430423778413548844284547999005087246740792034822543556256) (11319979652003507054954326472107040334522151562045726562699731808082859655) := rfl
  have hInt19 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11319979652003507054954326472107040334522151562045726562699731808082859655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288504846586632237241 : Int) * (2265640923387890430423778413548844284547999005087246740792034822543556256 : Int) * (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) = (653648387022419130566089150385909216256100861645178000320381620452383030191121404625621729696 : Int) * 283844281499574226940089 * 11319979652003507054954326472107040334522151562045726562699731808082859655 := rfl
  have hBridge23 : ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH2) = N3.frac (653648387022419130566089150385909216256100861645178000320381620452383030191121404625621729696) (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 + (653648387022419130566089150385909216256100861645178000320381620452383030191121404625621729696 : Int) * 3) * (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) = (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461 : Int) * 3 * 3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH2)) = N3.frac (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461) (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461 : Int) * 3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 = (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461 : Int) * 3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH2)) = q11EdgeS003G018082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 1 4 q11EdgeS003G018082F01LogH2 q11EdgeS003G018082F01LogH1 q11EdgeS003G018082F01LogH2_exact hBridge32
theorem q11EdgeS003G018082F01LogH0_exact : hsum (q11EdgeS003G018082F01LogY ^ 2) 0 6 = q11EdgeS003G018082F01LogH0 := by
  have hBridge1 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt2 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge6 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge8 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F01LogH0 = N3.frac (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356) (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F01LogH1 = N3.frac (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461) (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295) := rfl
  have hInt19 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288504846586632237241 : Int) * (1071690812024601003503608763367439734292783658131050688939115900933276821106786583651978781799461 : Int) * (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) = (309187993311460839415869778135269330227835004462829693121595902797234219349868514302422999374404607591685578237927101 : Int) * 283844281499574226940089 * 3213111490912735753119128022651161475229582671808216532816386557938473314229786386742059480209295 := rfl
  have hBridge23 : ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH1) = N3.frac (309187993311460839415869778135269330227835004462829693121595902797234219349868514302422999374404607591685578237927101) (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 + (309187993311460839415869778135269330227835004462829693121595902797234219349868514302422999374404607591685578237927101 : Int) * 1) * (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) = (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356 : Int) * 1 * 912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH1)) = N3.frac (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356) (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356 : Int) * 912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 = (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356 : Int) * 912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F01LogY ^ 2) * q11EdgeS003G018082F01LogH1)) = q11EdgeS003G018082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 0 5 q11EdgeS003G018082F01LogH1 q11EdgeS003G018082F01LogH0 q11EdgeS003G018082F01LogH1_exact hBridge32
theorem q11EdgeS003G018082F01LogP0_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F01LogP0 := by
  have hBridge1 : q11EdgeS003G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082F01LogP1_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F01LogP1 := by
  have hBridge1 : q11EdgeS003G018082F01LogP1 = N3.frac (288504846586632237241) (283844281499574226940089) := rfl
  have hBridge2 : q11EdgeS003G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt4 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge8 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge10 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (288504846586632237241 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 1 * 283844281499574226940089 := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogP0 * (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288504846586632237241 : Int) * 283844281499574226940089 = (288504846586632237241 : Int) * 283844281499574226940089 := rfl
  have hBridge19 : (q11EdgeS003G018082F01LogP0 * (q11EdgeS003G018082F01LogY ^ 2)) = q11EdgeS003G018082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 0 q11EdgeS003G018082F01LogP0 q11EdgeS003G018082F01LogP1 q11EdgeS003G018082F01LogP0_exact hBridge19
theorem q11EdgeS003G018082F01LogP2_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F01LogP2 := by
  have hBridge1 : q11EdgeS003G018082F01LogP2 = N3.frac (83235046503976202871837721542380907292081) (80567576140009535753455192784805545975995327921) := rfl
  have hBridge2 : q11EdgeS003G018082F01LogP1 = N3.frac (288504846586632237241) (283844281499574226940089) := rfl
  have hBridge3 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt4 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge8 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge10 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge9.trans hBridge8
  have hInt11 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80567576140009535753455192784805545975995327921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288504846586632237241 : Int) * (288504846586632237241 : Int) * (80567576140009535753455192784805545975995327921 : Int) = (83235046503976202871837721542380907292081 : Int) * 283844281499574226940089 * 283844281499574226940089 := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogP1 * (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (83235046503976202871837721542380907292081) (80567576140009535753455192784805545975995327921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80567576140009535753455192784805545975995327921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80567576140009535753455192784805545975995327921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83235046503976202871837721542380907292081 : Int) * 80567576140009535753455192784805545975995327921 = (83235046503976202871837721542380907292081 : Int) * 80567576140009535753455192784805545975995327921 := rfl
  have hBridge19 : (q11EdgeS003G018082F01LogP1 * (q11EdgeS003G018082F01LogY ^ 2)) = q11EdgeS003G018082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 1 q11EdgeS003G018082F01LogP1 q11EdgeS003G018082F01LogP2 q11EdgeS003G018082F01LogP1_exact hBridge19
theorem q11EdgeS003G018082F01LogP3_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F01LogP3 := by
  have hBridge1 : q11EdgeS003G018082F01LogP3 = N3.frac (24013714322260854344690535083505737913144998767082888072588521) (22868645761623246575665306004256647140448791034435811237777235975924969) := rfl
  have hBridge2 : q11EdgeS003G018082F01LogP2 = N3.frac (83235046503976202871837721542380907292081) (80567576140009535753455192784805545975995327921) := rfl
  have hBridge3 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt4 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge8 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge10 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge9.trans hBridge8
  have hInt11 : (80567576140009535753455192784805545975995327921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22868645761623246575665306004256647140448791034435811237777235975924969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83235046503976202871837721542380907292081 : Int) * (288504846586632237241 : Int) * (22868645761623246575665306004256647140448791034435811237777235975924969 : Int) = (24013714322260854344690535083505737913144998767082888072588521 : Int) * 80567576140009535753455192784805545975995327921 * 283844281499574226940089 := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogP2 * (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (24013714322260854344690535083505737913144998767082888072588521) (22868645761623246575665306004256647140448791034435811237777235975924969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22868645761623246575665306004256647140448791034435811237777235975924969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22868645761623246575665306004256647140448791034435811237777235975924969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24013714322260854344690535083505737913144998767082888072588521 : Int) * 22868645761623246575665306004256647140448791034435811237777235975924969 = (24013714322260854344690535083505737913144998767082888072588521 : Int) * 22868645761623246575665306004256647140448791034435811237777235975924969 := rfl
  have hBridge19 : (q11EdgeS003G018082F01LogP2 * (q11EdgeS003G018082F01LogY ^ 2)) = q11EdgeS003G018082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 2 q11EdgeS003G018082F01LogP2 q11EdgeS003G018082F01LogP3 q11EdgeS003G018082F01LogP2_exact hBridge19
theorem q11EdgeS003G018082F01LogP4_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F01LogP4 := by
  have hBridge1 : q11EdgeS003G018082F01LogP4 = N3.frac (6928072966519081111877502775346263622582631034416283661781409369782964480245310561) (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241) := rfl
  have hBridge2 : q11EdgeS003G018082F01LogP3 = N3.frac (24013714322260854344690535083505737913144998767082888072588521) (22868645761623246575665306004256647140448791034435811237777235975924969) := rfl
  have hBridge3 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt4 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge8 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge10 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge9.trans hBridge8
  have hInt11 : (22868645761623246575665306004256647140448791034435811237777235975924969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24013714322260854344690535083505737913144998767082888072588521 : Int) * (288504846586632237241 : Int) * (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 : Int) = (6928072966519081111877502775346263622582631034416283661781409369782964480245310561 : Int) * 22868645761623246575665306004256647140448791034435811237777235975924969 * 283844281499574226940089 := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogP3 * (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (6928072966519081111877502775346263622582631034416283661781409369782964480245310561) (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6928072966519081111877502775346263622582631034416283661781409369782964480245310561 : Int) * 6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 = (6928072966519081111877502775346263622582631034416283661781409369782964480245310561 : Int) * 6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 := rfl
  have hBridge19 : (q11EdgeS003G018082F01LogP3 * (q11EdgeS003G018082F01LogY ^ 2)) = q11EdgeS003G018082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 3 q11EdgeS003G018082F01LogP3 q11EdgeS003G018082F01LogP4 q11EdgeS003G018082F01LogP3_exact hBridge19
theorem q11EdgeS003G018082F01LogP5_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F01LogP5 := by
  have hBridge1 : q11EdgeS003G018082F01LogP5 = N3.frac (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201) (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449) := rfl
  have hBridge2 : q11EdgeS003G018082F01LogP4 = N3.frac (6928072966519081111877502775346263622582631034416283661781409369782964480245310561) (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241) := rfl
  have hBridge3 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt4 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge8 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge10 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge9.trans hBridge8
  have hInt11 : (6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6928072966519081111877502775346263622582631034416283661781409369782964480245310561 : Int) * (288504846586632237241 : Int) * (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 : Int) = (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201 : Int) * 6491134325076233844685107116466992879251682165269124308719972844320148109555124013620322182241 * 283844281499574226940089 := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogP4 * (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201) (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201 : Int) * 1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 = (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201 : Int) * 1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 := rfl
  have hBridge19 : (q11EdgeS003G018082F01LogP4 * (q11EdgeS003G018082F01LogY ^ 2)) = q11EdgeS003G018082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 4 q11EdgeS003G018082F01LogP4 q11EdgeS003G018082F01LogP5 q11EdgeS003G018082F01LogP4_exact hBridge19
theorem q11EdgeS003G018082F01LogP6_exact : (q11EdgeS003G018082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F01LogP6 := by
  have hBridge1 : q11EdgeS003G018082F01LogP6 = N3.frac (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441) (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961) := rfl
  have hBridge2 : q11EdgeS003G018082F01LogP5 = N3.frac (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201) (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449) := rfl
  have hBridge3 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hInt4 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge8 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge10 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge9.trans hBridge8
  have hInt11 : (1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1998782628346581596361707949842091654146169336224912711842224148923895166894503681279021888898274802201 : Int) * (288504846586632237241 : Int) * (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 : Int) = (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441 : Int) * 1842471358618487278246745791361715054295581028453347206683404215627828660672690444792342556408500504624993580446759449 * 283844281499574226940089 := rfl
  have hBridge15 : (q11EdgeS003G018082F01LogP5 * (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441) (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441 : Int) * 522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 = (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441 : Int) * 522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 := rfl
  have hBridge19 : (q11EdgeS003G018082F01LogP5 * (q11EdgeS003G018082F01LogY ^ 2)) = q11EdgeS003G018082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01LogY ^ 2) 5 q11EdgeS003G018082F01LogP5 q11EdgeS003G018082F01LogP6 q11EdgeS003G018082F01LogP5_exact hBridge19
def q11EdgeS003G018082F01LogPositive : QI := ⟨((2978361977281 : Rat) / 1099511627776), ((2978361977283 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082F01LogPositive_exact : logPos q11EdgeS003G018082F01LogArgument q11EdgeS003G018082F01LogK = q11EdgeS003G018082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082F01LogArgument q11EdgeS003G018082F01LogK q11EdgeS003G018082F01LogDown q11EdgeS003G018082F01LogUp q11EdgeS003G018082F01LogY q11EdgeS003G018082F01LogH0 q11EdgeS003G018082F01LogP6 q11EdgeS003G018082F01LogPositive
    q11EdgeS003G018082F01LogDown_exact q11EdgeS003G018082F01LogUp_exact q11EdgeS003G018082F01LogY_exact q11EdgeS003G018082F01LogH0_exact q11EdgeS003G018082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01LogDown = N3.frac (257892476523) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G018082F01LogUp = N3.frac (1031569906093) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082F01LogY = N3.frac (-16985430421) (532770383467) := rfl
  have hBridge7 : q11EdgeS003G018082F01LogH0 = N3.frac (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356) (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255) := rfl
  have hBridge8 : q11EdgeS003G018082F01LogP6 = N3.frac (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441) (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (257892476523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257892476522 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (532770383467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532770383466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16985430421 : Int) * 1 < (0 : Int) * 532770383467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16985430420 rfl
  have hBridge16 : q11EdgeS003G018082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082F01LogY) = N3.frac (16985430421) (532770383467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16985430421) (532770383467))
  have hInt18 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16985430421 : Int) * (912332510509462663571555036502184221206540444088869697001406682638572421252331638686511988421582154396963507899383854356 : Int) * (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) = (-15496360378074729334191979427279965303827765383193936978952745547081900551950980732926661210517141298244902877101068326934635763876 : Int) * 532770383467 * 912023322516151202732139166724048951876312609084406867308285086735775187032981770172209565422207749789371822321145927255 := rfl
  have hBridge22 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0) = N3.frac (-15496360378074729334191979427279965303827765383193936978952745547081900551950980732926661210517141298244902877101068326934635763876) (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15496360378074729334191979427279965303827765383193936978952745547081900551950980732926661210517141298244902877101068326934635763876 : Int) * (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) = (-30992720756149458668383958854559930607655530766387873957905491094163801103901961465853322421034282596489805754202136653869271527752 : Int) * 1 * 485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) = N3.frac (-30992720756149458668383958854559930607655530766387873957905491094163801103901961465853322421034282596489805754202136653869271527752) (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278625569434409884283152206073550567335855537803404029195616978403772563291550365629100274452351180846959964576270261719591349542507581085157932231061787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16985430421 : Int) * (576658475551156083110170098974394337477047485580232394633135743690713747937664867213307065862248900519284653926389380967441 : Int) * (278625569434409884283152206073550567335855537803404029195616978403772563291550365629100274452351180846959964576270261719591349542507581085157932231061787 : Int) = (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * 532770383467 * 522974958970608879442680768112101773171396447036287091111952645563052400031037188519178453307331918922444978401677513680425344990975117650961 := rfl
  have hBridge32 : ((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) = N3.frac (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661) (278625569434409884283152206073550567335855537803404029195616978403772563291550365629100274452351180846959964576270261719591349542507581085157932231061787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (532770383467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16985430421 : Int) * (-16985430421 : Int) * (283844281499574226940089 : Int) = (288504846586632237241 : Int) * 532770383467 * 532770383467 := rfl
  have hBridge37 : (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) = N3.frac (288504846586632237241) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082F01LogY ^ 2) = (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogY) := pow_two q11EdgeS003G018082F01LogY
  have hBridge39 : (q11EdgeS003G018082F01LogY ^ 2) = N3.frac (288504846586632237241) (283844281499574226940089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 283844281499574226940089 - (288504846586632237241 : Int) * 1) * (283844281499574226940089 : Int) = (283555776652987594702848 : Int) * 1 * 283844281499574226940089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2)) = N3.frac (283555776652987594702848) (283844281499574226940089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (278625569434409884283152206073550567335855537803404029195616978403772563291550365629100274452351180846959964576270261719591349542507581085157932231061787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (283844281499574226940089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (278342368988235286782809821955920496067250383420787449932005481796180799154244270164834998637188718041369405831617780008492129050580325282692972553437184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (283555776652987594702848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * 283844281499574226940089 * (278342368988235286782809821955920496067250383420787449932005481796180799154244270164834998637188718041369405831617780008492129050580325282692972553437184 : Int) = (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * 278625569434409884283152206073550567335855537803404029195616978403772563291550365629100274452351180846959964576270261719591349542507581085157932231061787 * (283555776652987594702848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))) = N3.frac (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661) (278342368988235286782809821955920496067250383420787449932005481796180799154244270164834998637188718041369405831617780008492129050580325282692972553437184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (278342368988235286782809821955920496067250383420787449932005481796180799154244270164834998637188718041369405831617780008492129050580325282692972553437184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * (139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 : Int) = (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * 1 * 278342368988235286782809821955920496067250383420787449932005481796180799154244270164834998637188718041369405831617780008492129050580325282692972553437184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2)))) = N3.frac (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661) (139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G018082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G018082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1031569906093 : Int) * 274877906944 - (257892476523 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G018082F01LogUp - q11EdgeS003G018082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1031569906092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (257892476523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1031569906092 : Int) = (1 : Int) * 1099511627776 * (257892476523 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082F01LogUp - q11EdgeS003G018082F01LogDown) / q11EdgeS003G018082F01LogDown) = N3.frac (1) (1031569906092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (189778887946524059170097605879036701864034352332355079499094646679214181241530184203296589979901398664570049430648486369426451625395676329108844922798080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30992720756149458668383958854559930607655530766387873957905491094163801103901961465853322421034282596489805754202136653869271527752 : Int) * 139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 - (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * 485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085) * (189778887946524059170097605879036701864034352332355079499094646679214181241530184203296589979901398664570049430648486369426451625395676329108844922798080 : Int) = (-12104910474654447264800898245548185277921804290816646468077969917130209102189822901110333990836418953189561855488830328840137663891663109096647283235361 : Int) * 485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 * 139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) = N3.frac (-12104910474654447264800898245548185277921804290816646468077969917130209102189822901110333990836418953189561855488830328840137663891663109096647283235361) (189778887946524059170097605879036701864034352332355079499094646679214181241530184203296589979901398664570049430648486369426451625395676329108844922798080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (189778887946524059170097605879036701864034352332355079499094646679214181241530184203296589979901398664570049430648486369426451625395676329108844922798080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18098725123073964993486176097778005777743754609332569074544396083756845592644709034280451772680415979821209853234146725599904215373580582533726208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12104910474654447264800898245548185277921804290816646468077969917130209102189822901110333990836418953189561855488830328840137663891663109096647283235361 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 189778887946524059170097605879036701864034352332355079499094646679214181241530184203296589979901398664570049430648486369426451625395676329108844922798080) * (18098725123073964993486176097778005777743754609332569074544396083756845592644709034280451772680415979821209853234146725599904215373580582533726208000000000000000000000 : Int) = (49025906940945178501791632591268075886575251758098633032650579463937113713908754958275196363348282292107382086878258987328262378184400588473110392624970056755844262319 : Int) * 189778887946524059170097605879036701864034352332355079499094646679214181241530184203296589979901398664570049430648486369426451625395676329108844922798080 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogK : Rat) * L2.lo)) = N3.frac (49025906940945178501791632591268075886575251758098633032650579463937113713908754958275196363348282292107382086878258987328262378184400588473110392624970056755844262319) (18098725123073964993486176097778005777743754609332569074544396083756845592644709034280451772680415979821209853234146725599904215373580582533726208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30992720756149458668383958854559930607655530766387873957905491094163801103901961465853322421034282596489805754202136653869271527752 : Int) * 139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 + (9794792413154091275778687493604258479832782750836038152051340995506708109423338847267831332510893070354060257959751286175730771922661 : Int) * 485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085) * (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 : Int) = (-133154015221198919618966108306407299783779222390855356753874186563351155562547822047012430616500443067050240435050341506619706564015755614791196957909141 : Int) * 485899015267777291580555041940781406262022497895866714466083231766376301703065343671068552796675046613022814259081505686511636693085 * 139171184494117643391404910977960248033625191710393724966002740898090399577122135082417499318594359020684702915808890004246064525290162641346486276718592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) = N3.frac (-133154015221198919618966108306407299783779222390855356753874186563351155562547822047012430616500443067050240435050341506619706564015755614791196957909141) (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1031569906092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-133154015221198919618966108306407299783779222390855356753874186563351155562547822047012430616500443067050240435050341506619706564015755614791196957909141 : Int) * 1031569906092 + (1 : Int) * 2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880) * (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 : Int) = (-133154015219175239250739482221607357912590311352232058586330936767271836695492719474169672067149422445827676883300321089703694406030780576807940071268501 : Int) * 2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 * 1031569906092 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogUp - q11EdgeS003G018082F01LogDown) / q11EdgeS003G018082F01LogDown)) = N3.frac (-133154015219175239250739482221607357912590311352232058586330936767271836695492719474169672067149422445827676883300321089703694406030780576807940071268501) (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (199085976353813614928347937075558063555181300702658259819988356921325301519091799377084969499484575778033308385575613981598946369109386407870988288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-133154015219175239250739482221607357912590311352232058586330936767271836695492719474169672067149422445827676883300321089703694406030780576807940071268501 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880) * (199085976353813614928347937075558063555181300702658259819988356921325301519091799377084969499484575778033308385575613981598946369109386407870988288000000000000000000000 : Int) = (539284976350589956747706755877631785606441713440936299594636133684281312121474268645863569165711426157414387148908879911176501057920981453321053147518267250451141932411 : Int) * 2087567767411764650871073664669403720504377875655905874490041113471355993656832026236262489778915385310270543737133350063690967879352439620197294150778880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogUp - q11EdgeS003G018082F01LogDown) / q11EdgeS003G018082F01LogDown)) + ((q11EdgeS003G018082F01LogK : Rat) * L2.hi)) = N3.frac (539284976350589956747706755877631785606441713440936299594636133684281312121474268645863569165711426157414387148908879911176501057920981453321053147518267250451141932411) (199085976353813614928347937075558063555181300702658259819988356921325301519091799377084969499484575778033308385575613981598946369109386407870988288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18098725123073964993486176097778005777743754609332569074544396083756845592644709034280451772680415979821209853234146725599904215373580582533726208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2978361977281 : Int) * 18098725123073964993486176097778005777743754609332569074544396083756845592644709034280451772680415979821209853234146725599904215373580582533726208000000000000000000000 ≤ (49025906940945178501791632591268075886575251758098633032650579463937113713908754958275196363348282292107382086878258987328262378184400588473110392624970056755844262319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9445463671735154883832923237918205263425671918562177987061863150322066248221762064700133642656420389405335177596664882886860638985308473253012158877430663513630572544 rfl
  have hInt115 : (49025906940945178501791632591268075886575251758098633032650579463937113713908754958275196363348282292107382086878258987328262378184400588473110392624970056755844262319 : Int) * 1099511627776 < ((2978361977281 : Int)+1) * 18098725123073964993486176097778005777743754609332569074544396083756845592644709034280451772680415979821209853234146725599904215373580582533726208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8653261451338810109653252859859800514318082690770391087482532933434779344422946969580318130023995590415874675637481842713043576388272109280714049122569336486369427455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogK : Rat) * L2.lo))) = N3.frac (2978361977281) 1099511627776 := root129_rdn_cert (2978361977281 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (199085976353813614928347937075558063555181300702658259819988356921325301519091799377084969499484575778033308385575613981598946369109386407870988288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2978361977283 : Int)-1) * 199085976353813614928347937075558063555181300702658259819988356921325301519091799377084969499484575778033308385575613981598946369109386407870988288000000000000000000000 < (539284976350589956747706755877631785606441713440936299594636133684281312121474268645863569165711426157414387148908879911176501057920981453321053147518267250451141932411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117012422301975488102349256287374379948538129834568199214514411042203098106526542800989465296869720939201347482378301606377669032125301947274206022526936463228782247935 rfl
  have hInt119 : (539284976350589956747706755877631785606441713440936299594636133684281312121474268645863569165711426157414387148908879911176501057920981453321053147518267250451141932411 : Int) * 1099511627776 ≤ (2978361977283 : Int) * 199085976353813614928347937075558063555181300702658259819988356921325301519091799377084969499484575778033308385575613981598946369109386407870988288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82073554051838126825998680788183683606643170868090060605473945879122203412565256576095504202614854838831960903197312375221277336984084460596782265473063536771217752064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogUp - q11EdgeS003G018082F01LogDown) / q11EdgeS003G018082F01LogDown)) + ((q11EdgeS003G018082F01LogK : Rat) * L2.hi))) = N3.frac (2978361977283) 1099511627776 := root129_rup_cert (2978361977283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082F01LogPositive.lo = N3.frac (2978361977281) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G018082F01LogPositive.hi = N3.frac (2978361977283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2978361977281 : Int) * 1099511627776 = (2978361977281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogK : Rat) * L2.lo))) = q11EdgeS003G018082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2978361977283 : Int) * 1099511627776 = (2978361977283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082F01LogY * q11EdgeS003G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F01LogY) * q11EdgeS003G018082F01LogP6) / ((1 : Rat) - (q11EdgeS003G018082F01LogY ^ 2))))) + ((q11EdgeS003G018082F01LogUp - q11EdgeS003G018082F01LogDown) / q11EdgeS003G018082F01LogDown)) + ((q11EdgeS003G018082F01LogK : Rat) * L2.hi))) = q11EdgeS003G018082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082F01LogValue : QI := ⟨((2978361977281 : Rat) / 1099511627776), ((2978361977283 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082F01LogValue_exact : logI q11EdgeS003G018082F01LogArgument = q11EdgeS003G018082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082F01LogArgument q11EdgeS003G018082F01LogK q11EdgeS003G018082F01LogPositive q11EdgeS003G018082F01LogValue q11EdgeS003G018082F01LogK_exact q11EdgeS003G018082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01LogArgument = N3.frac (388300413157571570530023795335133254692132201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (388300413157571570530023795335133254692132201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388300413157571570530023795335133254692132200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F01LogPositive.lo = N3.frac (2978361977281) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082F01LogPositive.hi = N3.frac (2978361977283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082F01LogValue.lo = N3.frac (2978361977281) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082F01LogValue.hi = N3.frac (2978361977283) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2978361977281 : Int) * 1099511627776 = (2978361977281 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082F01LogPositive.lo = q11EdgeS003G018082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2978361977283 : Int) * 1099511627776 = (2978361977283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082F01LogPositive.hi = q11EdgeS003G018082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082F01AtanMagnitude : Rat := ((19648053721128139461101 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082F01AtanReduced : Rat := ((1501465327350000000000 : Rat) / 19648053721128139461101)
def q11EdgeS003G018082F01AtanRatio : Rat := ((1501465327350000000000 : Rat) / 19648053721128139461101)
def q11EdgeS003G018082F01AtanDown : Rat := ((42011249805 : Rat) / 549755813888)
def q11EdgeS003G018082F01AtanUp : Rat := ((84022499611 : Rat) / 1099511627776)
def q11EdgeS003G018082F01AtanIndex : Nat := 0
theorem q11EdgeS003G018082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082F01AtanArgument = q11EdgeS003G018082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082F01AtanArgument = N3.frac (19648053721128139461101) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (19648053721128139461101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19648053721128139461101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082F01AtanMagnitude = N3.frac (19648053721128139461101) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19648053721128139461101 : Int) * 1501465327350000000000 = (19648053721128139461101 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082F01AtanArgument = q11EdgeS003G018082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082F01AtanMagnitude = q11EdgeS003G018082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G018082F01AtanMagnitude = N3.frac (19648053721128139461101) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (19648053721128139461101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18146588393778139461100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (19648053721128139461101 : Int) = (1501465327350000000000 : Int) * 1 * (19648053721128139461101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082F01AtanMagnitude) = N3.frac (1501465327350000000000) (19648053721128139461101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082F01AtanReduced = N3.frac (1501465327350000000000) (19648053721128139461101) := rfl
  have hInt14 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 19648053721128139461101 = (1501465327350000000000 : Int) * 19648053721128139461101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082F01AtanMagnitude) = q11EdgeS003G018082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082F01AtanIndex_exact : atIdx q11EdgeS003G018082F01AtanReduced = q11EdgeS003G018082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G018082F01AtanReduced = N3.frac (1501465327350000000000) (19648053721128139461101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19648053721128139461101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19648053721128139461100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1501465327350000000000 : Int) * 8 < (1 : Int) * 19648053721128139461101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7636331102328139461100 rfl
  have hBridge13 : q11EdgeS003G018082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G018082F01AtanIndex]
theorem q11EdgeS003G018082F01AtanRatio_exact : (q11EdgeS003G018082F01AtanReduced - (q11EdgeS003G018082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082F01AtanReduced * ((q11EdgeS003G018082F01AtanIndex : Rat) / 4)) = q11EdgeS003G018082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G018082F01AtanReduced = N3.frac (1501465327350000000000) (19648053721128139461101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G018082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G018082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 1 - (0 : Int) * 19648053721128139461101) * (19648053721128139461101 : Int) = (1501465327350000000000 : Int) * 19648053721128139461101 * 1 := rfl
  have hBridge16 : (q11EdgeS003G018082F01AtanReduced - ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1501465327350000000000) (19648053721128139461101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19648053721128139461101 * 1 := rfl
  have hBridge22 : (q11EdgeS003G018082F01AtanReduced * ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082F01AtanReduced * ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1501465327350000000000 : Int) * 1 * (19648053721128139461101 : Int) = (1501465327350000000000 : Int) * 19648053721128139461101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F01AtanReduced - ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F01AtanReduced * ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1501465327350000000000) (19648053721128139461101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082F01AtanRatio = N3.frac (1501465327350000000000) (19648053721128139461101) := rfl
  have hInt35 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19648053721128139461101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1501465327350000000000 : Int) * 19648053721128139461101 = (1501465327350000000000 : Int) * 19648053721128139461101 := rfl
  have hBridge38 : ((q11EdgeS003G018082F01AtanReduced - ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F01AtanReduced * ((q11EdgeS003G018082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082F01AtanDown_exact : rdn q11EdgeS003G018082F01AtanRatio = q11EdgeS003G018082F01AtanDown := by
  have hBridge1 : q11EdgeS003G018082F01AtanRatio = N3.frac (1501465327350000000000) (19648053721128139461101) := rfl
  have hInt2 : 0 < (19648053721128139461101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84022499610 : Int) * 19648053721128139461101 ≤ (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3075045843215617329390 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 < ((84022499610 : Int)+1) * 19648053721128139461101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16573007877912522131710 rfl
  have hBridge5 : (rdn q11EdgeS003G018082F01AtanRatio) = N3.frac (84022499610) 1099511627776 := root129_rdn_cert (84022499610 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84022499610 : Int) * 549755813888 = (42011249805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082F01AtanRatio) = q11EdgeS003G018082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082F01AtanUp_exact : rup q11EdgeS003G018082F01AtanRatio = q11EdgeS003G018082F01AtanUp := by
  have hBridge1 : q11EdgeS003G018082F01AtanRatio = N3.frac (1501465327350000000000) (19648053721128139461101) := rfl
  have hInt2 : 0 < (19648053721128139461101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84022499611 : Int)-1) * 19648053721128139461101 < (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3075045843215617329389 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 ≤ (84022499611 : Int) * 19648053721128139461101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16573007877912522131711 rfl
  have hBridge5 : (rup q11EdgeS003G018082F01AtanRatio) = N3.frac (84022499611) 1099511627776 := root129_rup_cert (84022499611 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F01AtanUp = N3.frac (84022499611) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84022499611 : Int) * 1099511627776 = (84022499611 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082F01AtanRatio) = q11EdgeS003G018082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082F01AtanH0 : Rat := ((27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039 : Rat) / (11 * 2 ^ 390))
def q11EdgeS003G018082F01AtanH1 : Rat := ((91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371 : Rat) / (33 * 2 ^ 312))
def q11EdgeS003G018082F01AtanH2 : Rat := ((302415861038232274994971711760725767429323577290843957912817826399404899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS003G018082F01AtanH3 : Rat := ((1000240459940076519470537122229873638328028250871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G018082F01AtanH4 : Rat := ((3308661497948627217599759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G018082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F01AtanP1 : Rat := ((1764945110178112538025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G018082F01AtanP2 : Rat := ((3115031241941629806065549691701707070900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G018082F01AtanP3 : Rat := ((5497859158516932552175031781494259068544228717316948941308765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G018082F01AtanP4 : Rat := ((9703419638272412608588583858648516680737271003015406372889994934265684760648625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G018082F01AtanP5 : Rat := ((17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G018082F01AtanP6 : Rat := ((30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G018082F01AtanH6_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 6 0 = q11EdgeS003G018082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082F01AtanH5_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 5 1 = q11EdgeS003G018082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1764945110178112538025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH6)) = q11EdgeS003G018082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F01AtanDown ^ 2) 5 0 q11EdgeS003G018082F01AtanH6 q11EdgeS003G018082F01AtanH5 q11EdgeS003G018082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d940189195d1a433 : q11EdgeS003G018082F01AtanH4 = N3.frac (3308661497948627217599759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanH4_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 4 2 = q11EdgeS003G018082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH4 = N3.frac (3308661497948627217599759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d940189195d1a433
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1764945110178112538025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1764945110178112538025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH5) = N3.frac (-1764945110178112538025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1764945110178112538025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308661497948627217599759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH5)) = N3.frac (3308661497948627217599759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308661497948627217599759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308661497948627217599759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH5)) = q11EdgeS003G018082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F01AtanDown ^ 2) 4 1 q11EdgeS003G018082F01AtanH5 q11EdgeS003G018082F01AtanH4 q11EdgeS003G018082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b528a37e02ca03a : q11EdgeS003G018082F01AtanH3 = N3.frac (1000240459940076519470537122229873638328028250871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanH3_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 3 3 = q11EdgeS003G018082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH3 = N3.frac (1000240459940076519470537122229873638328028250871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b528a37e02ca03a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F01AtanH4 = N3.frac (3308661497948627217599759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d940189195d1a433
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1764945110178112538025 : Int) * (3308661497948627217599759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-648845103559890970642314323224419669346481775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH4) = N3.frac (-648845103559890970642314323224419669346481775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-648845103559890970642314323224419669346481775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000240459940076519470537122229873638328028250871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH4)) = N3.frac (1000240459940076519470537122229873638328028250871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000240459940076519470537122229873638328028250871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000240459940076519470537122229873638328028250871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH4)) = q11EdgeS003G018082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F01AtanDown ^ 2) 3 2 q11EdgeS003G018082F01AtanH4 q11EdgeS003G018082F01AtanH3 q11EdgeS003G018082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d440c7955372b0f : q11EdgeS003G018082F01AtanH2 = N3.frac (302415861038232274994971711760725767429323577290843957912817826399404899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanH2_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 2 4 = q11EdgeS003G018082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH2 = N3.frac (302415861038232274994971711760725767429323577290843957912817826399404899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d440c7955372b0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F01AtanH3 = N3.frac (1000240459940076519470537122229873638328028250871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b528a37e02ca03a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1764945110178112538025 : Int) * (1000240459940076519470537122229873638328028250871 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-252195644110506330431509235892670495705043496930610102866647889552825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH3) = N3.frac (-252195644110506330431509235892670495705043496930610102866647889552825) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-252195644110506330431509235892670495705043496930610102866647889552825 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302415861038232274994971711760725767429323577290843957912817826399404899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH3)) = N3.frac (302415861038232274994971711760725767429323577290843957912817826399404899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302415861038232274994971711760725767429323577290843957912817826399404899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302415861038232274994971711760725767429323577290843957912817826399404899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH3)) = q11EdgeS003G018082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F01AtanDown ^ 2) 2 3 q11EdgeS003G018082F01AtanH3 q11EdgeS003G018082F01AtanH2 q11EdgeS003G018082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04602d4dc0340e46 : q11EdgeS003G018082F01AtanH1 = N3.frac (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371) (((33 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanH1_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 1 5 = q11EdgeS003G018082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH1 = N3.frac (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_04602d4dc0340e46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F01AtanH2 = N3.frac (302415861038232274994971711760725767429323577290843957912817826399404899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d440c7955372b0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1764945110178112538025 : Int) * (302415861038232274994971711760725767429323577290843957912817826399404899 : Int) * (((11 * 2 ^ 312 : Nat) : Int) : Int) = (-106749479035946326669017171863849317794032705260006958690303619992509369627911148782101756895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH2) = N3.frac (-106749479035946326669017171863849317794032705260006958690303619992509369627911148782101756895) (((11 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 312 : Nat) : Int) + (-106749479035946326669017171863849317794032705260006958690303619992509369627911148782101756895 : Int) * 3) * (((33 * 2 ^ 312 : Nat) : Int) : Int) = (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371 : Int) * 3 * ((11 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH2)) = N3.frac (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371) (((33 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371 : Int) * ((33 * 2 ^ 312 : Nat) : Int) = (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371 : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH2)) = q11EdgeS003G018082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F01AtanDown ^ 2) 1 4 q11EdgeS003G018082F01AtanH2 q11EdgeS003G018082F01AtanH1 q11EdgeS003G018082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e5acd53c422cffd : q11EdgeS003G018082F01AtanH0 = N3.frac (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039) (((11 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanH0_exact : hsum (-q11EdgeS003G018082F01AtanDown ^ 2) 0 6 = q11EdgeS003G018082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge8 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (-1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F01AtanH0 = N3.frac (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3e5acd53c422cffd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F01AtanH1 = N3.frac (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_04602d4dc0340e46
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1764945110178112538025 : Int) * (91460444512618766122904037421381394470952861829232402832591033226133475733253165187452846902371 : Int) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (-53807554772421025487963450806506142935043702365581500264491140042797930105824191803293868212440048434201019400052425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH1) = N3.frac (-53807554772421025487963450806506142935043702365581500264491140042797930105824191803293868212440048434201019400052425) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 390 : Nat) : Int) + (-53807554772421025487963450806506142935043702365581500264491140042797930105824191803293868212440048434201019400052425 : Int) * 1) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039 : Int) * 1 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH1)) = N3.frac (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) = (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F01AtanDown ^ 2)) * q11EdgeS003G018082F01AtanH1)) = q11EdgeS003G018082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F01AtanDown ^ 2) 0 5 q11EdgeS003G018082F01AtanH1 q11EdgeS003G018082F01AtanH0 q11EdgeS003G018082F01AtanH1_exact hBridge33
theorem q11EdgeS003G018082F01AtanP0_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5c31d9e26bcb9992 : q11EdgeS003G018082F01AtanP1 = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanP1_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP1 = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c31d9e26bcb9992
  have hBridge2 : q11EdgeS003G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge10 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1764945110178112538025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01AtanP0 * (q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1764945110178112538025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1764945110178112538025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F01AtanP0 * (q11EdgeS003G018082F01AtanDown ^ 2)) = q11EdgeS003G018082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01AtanDown ^ 2) 0 q11EdgeS003G018082F01AtanP0 q11EdgeS003G018082F01AtanP1 q11EdgeS003G018082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_be75c956c009491f : q11EdgeS003G018082F01AtanP2 = N3.frac (3115031241941629806065549691701707070900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanP2_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP2 = N3.frac (3115031241941629806065549691701707070900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_be75c956c009491f
  have hBridge2 : q11EdgeS003G018082F01AtanP1 = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c31d9e26bcb9992
  have hBridge3 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge10 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1764945110178112538025 : Int) * (1764945110178112538025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3115031241941629806065549691701707070900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01AtanP1 * (q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (3115031241941629806065549691701707070900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3115031241941629806065549691701707070900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3115031241941629806065549691701707070900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F01AtanP1 * (q11EdgeS003G018082F01AtanDown ^ 2)) = q11EdgeS003G018082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01AtanDown ^ 2) 1 q11EdgeS003G018082F01AtanP1 q11EdgeS003G018082F01AtanP2 q11EdgeS003G018082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ecb82b067a34551 : q11EdgeS003G018082F01AtanP3 = N3.frac (5497859158516932552175031781494259068544228717316948941308765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanP3_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP3 = N3.frac (5497859158516932552175031781494259068544228717316948941308765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ecb82b067a34551
  have hBridge2 : q11EdgeS003G018082F01AtanP2 = N3.frac (3115031241941629806065549691701707070900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_be75c956c009491f
  have hBridge3 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge10 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3115031241941629806065549691701707070900625 : Int) * (1764945110178112538025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5497859158516932552175031781494259068544228717316948941308765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01AtanP2 * (q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (5497859158516932552175031781494259068544228717316948941308765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5497859158516932552175031781494259068544228717316948941308765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5497859158516932552175031781494259068544228717316948941308765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F01AtanP2 * (q11EdgeS003G018082F01AtanDown ^ 2)) = q11EdgeS003G018082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01AtanDown ^ 2) 2 q11EdgeS003G018082F01AtanP2 q11EdgeS003G018082F01AtanP3 q11EdgeS003G018082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9dde38f28cb05390 : q11EdgeS003G018082F01AtanP4 = N3.frac (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanP4_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP4 = N3.frac (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9dde38f28cb05390
  have hBridge2 : q11EdgeS003G018082F01AtanP3 = N3.frac (5497859158516932552175031781494259068544228717316948941308765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ecb82b067a34551
  have hBridge3 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge10 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5497859158516932552175031781494259068544228717316948941308765625 : Int) * (1764945110178112538025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01AtanP3 * (q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F01AtanP3 * (q11EdgeS003G018082F01AtanDown ^ 2)) = q11EdgeS003G018082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01AtanDown ^ 2) 3 q11EdgeS003G018082F01AtanP3 q11EdgeS003G018082F01AtanP4 q11EdgeS003G018082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_506a5e69d0e71439 : q11EdgeS003G018082F01AtanP5 = N3.frac (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanP5_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP5 = N3.frac (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_506a5e69d0e71439
  have hBridge2 : q11EdgeS003G018082F01AtanP4 = N3.frac (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9dde38f28cb05390
  have hBridge3 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge10 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9703419638272412608588583858648516680737271003015406372889994934265684760648625390625 : Int) * (1764945110178112538025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01AtanP4 * (q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F01AtanP4 * (q11EdgeS003G018082F01AtanDown ^ 2)) = q11EdgeS003G018082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01AtanDown ^ 2) 4 q11EdgeS003G018082F01AtanP4 q11EdgeS003G018082F01AtanP5 q11EdgeS003G018082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d477bf2cf14dcdb : q11EdgeS003G018082F01AtanP6 = N3.frac (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanP6_exact : (q11EdgeS003G018082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G018082F01AtanP6 = N3.frac (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d477bf2cf14dcdb
  have hBridge2 : q11EdgeS003G018082F01AtanP5 = N3.frac (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_506a5e69d0e71439
  have hBridge3 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42011249805 : Int) * (42011249805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1764945110178112538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F01AtanDown ^ 2) = (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanDown) := pow_two q11EdgeS003G018082F01AtanDown
  have hBridge10 : (q11EdgeS003G018082F01AtanDown ^ 2) = N3.frac (1764945110178112538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17126003042575164180725091919202354308525112803924500699054344584409188310979765963789124907301675791015625 : Int) * (1764945110178112538025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F01AtanP5 * (q11EdgeS003G018082F01AtanDown ^ 2)) = N3.frac (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F01AtanP5 * (q11EdgeS003G018082F01AtanDown ^ 2)) = q11EdgeS003G018082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F01AtanDown ^ 2) 5 q11EdgeS003G018082F01AtanP5 q11EdgeS003G018082F01AtanP6 q11EdgeS003G018082F01AtanP5_exact hBridge19
def q11EdgeS003G018082F01AtanSeries : QI := ⟨((4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Rat) / (143 * 2 ^ 507)), ((4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS003G018082F01AtanShifted : QI := ⟨((4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Rat) / (143 * 2 ^ 507)), ((4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS003G018082F01AtanPositive : QI := ⟨((8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817 : Rat) / (13637542724609375 * 2 ^ 507)), ((8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS003G018082F01AtanValue : QI := ⟨((1643249311651 : Rat) / 1099511627776), ((1643249311653 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_494c588b2bafd1f2 : q11EdgeS003G018082F01AtanSeries.lo = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fa2d497f3c8a6bc : q11EdgeS003G018082F01AtanSeries.hi = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanSeries_exact : atser q11EdgeS003G018082F01AtanRatio = q11EdgeS003G018082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082F01AtanRatio q11EdgeS003G018082F01AtanDown q11EdgeS003G018082F01AtanUp q11EdgeS003G018082F01AtanH0 q11EdgeS003G018082F01AtanP6 q11EdgeS003G018082F01AtanSeries
    q11EdgeS003G018082F01AtanDown_exact q11EdgeS003G018082F01AtanUp_exact q11EdgeS003G018082F01AtanH0_exact q11EdgeS003G018082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01AtanDown = N3.frac (42011249805) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G018082F01AtanUp = N3.frac (84022499611) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082F01AtanH0 = N3.frac (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3e5acd53c422cffd
  have hBridge7 : q11EdgeS003G018082F01AtanP6 = N3.frac (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d477bf2cf14dcdb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42011249805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42011249805 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (42011249805 : Int) * (27685204807489292339956480779694597975841092744042092953971107416546190197028212078632349575226540562693665085775946039 : Int) * (((11 * 2 ^ 429 : Nat) : Int) : Int) = (1163090055070019595356584696864430927172107502254125292524310560429010186688394386267941940758927835045288827609540021304629272395 : Int) * 549755813888 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanH0) = N3.frac (1163090055070019595356584696864430927172107502254125292524310560429010186688394386267941940758927835045288827609540021304629272395) (((11 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42011249805 : Int) * (30226455326888513696354841861156726243849378714931638053943964098497435179864931621932822166552287265291653606817242461181640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) = N3.frac (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) / (13 : Rat)) = N3.frac (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((1163090055070019595356584696864430927172107502254125292524310560429010186688394386267941940758927835045288827609540021304629272395 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanH0) - ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) / (13 : Rat))) = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((1163090055070019595356584696864430927172107502254125292524310560429010186688394386267941940758927835045288827609540021304629272395 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1269851165457586282282727179350326352486355593987042929782083941213927374493100748528263608967669455896287965857528424017954919776611328125 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (4569791193861243740900072777530740152212909114307913471663751353905182840714809357907553720173790331666514890989436981716368753638841448643195174301246815 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanH0) + ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) / (13 : Rat))) = N3.frac (4569791193861243740900072777530740152212909114307913471663751353905182840714809357907553720173790331666514890989436981716368753638841448643195174301246815) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84022499611 : Int) * 549755813888 - (42011249805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G018082F01AtanUp - q11EdgeS003G018082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((4569791193861243740900072777530740152212909114307913471663751353905182840714809357907553720173790331666514890989436981716368753638841448643195174301246815 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 507 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * ((143 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanH0) + ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F01AtanUp - q11EdgeS003G018082F01AtanDown)) = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082F01AtanSeries.lo = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_494c588b2bafd1f2
  have hBridge52 : q11EdgeS003G018082F01AtanSeries.hi = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fa2d497f3c8a6bc
  have hInt53 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanH0) - ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) / (13 : Rat))) = q11EdgeS003G018082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanH0) + ((q11EdgeS003G018082F01AtanDown * q11EdgeS003G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F01AtanUp - q11EdgeS003G018082F01AtanDown)) = q11EdgeS003G018082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6f431a7f9d6f2850 : q11EdgeS003G018082F01AtanShifted.lo = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1214e05b62564a4b : q11EdgeS003G018082F01AtanShifted.hi = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanShifted_exact : atanS q11EdgeS003G018082F01AtanReduced = q11EdgeS003G018082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082F01AtanReduced q11EdgeS003G018082F01AtanRatio q11EdgeS003G018082F01AtanIndex q11EdgeS003G018082F01AtanSeries q11EdgeS003G018082F01AtanShifted
    q11EdgeS003G018082F01AtanIndex_exact q11EdgeS003G018082F01AtanRatio_exact q11EdgeS003G018082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01AtanSeries.lo = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_494c588b2bafd1f2
  have hBridge5 : q11EdgeS003G018082F01AtanSeries.hi = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fa2d497f3c8a6bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G018082F01AtanSeries.lo) = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G018082F01AtanSeries.hi) = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G018082F01AtanShifted.lo = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f431a7f9d6f2850
  have hBridge17 : q11EdgeS003G018082F01AtanShifted.hi = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1214e05b62564a4b
  have hInt18 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G018082F01AtanSeries.lo) = q11EdgeS003G018082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G018082F01AtanSeries.hi) = q11EdgeS003G018082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G018082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_210cccd14e6a4585 : q11EdgeS003G018082F01AtanPositive.lo = N3.frac (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90a45905e5b7b69a : q11EdgeS003G018082F01AtanPositive.hi = N3.frac (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F01AtanPositive_exact : atanP q11EdgeS003G018082F01AtanMagnitude = q11EdgeS003G018082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082F01AtanMagnitude q11EdgeS003G018082F01AtanReduced q11EdgeS003G018082F01AtanShifted q11EdgeS003G018082F01AtanPositive
    q11EdgeS003G018082F01AtanReduced_exact q11EdgeS003G018082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01AtanMagnitude = N3.frac (19648053721128139461101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (19648053721128139461101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18146588393778139461100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082F01AtanShifted.lo = N3.frac (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f431a7f9d6f2850
  have hBridge24 : q11EdgeS003G018082F01AtanShifted.hi = N3.frac (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1214e05b62564a4b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (4569791193915737154315012583327562467137277129654843346468572017305190097212176076492908515544542745330831218122720093429059323350029078101464000570631519 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817 : Int) * 100000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F01AtanShifted.hi) = N3.frac (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (4569791193861215804174432710632529932214963407128158771840683638960727634868102651505314871957322709867117602261407263381119888013513053634960088852028065 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319 : Int) * 200000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F01AtanShifted.lo) = N3.frac (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082F01AtanPositive.lo = N3.frac (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_210cccd14e6a4585
  have hBridge46 : q11EdgeS003G018082F01AtanPositive.hi = N3.frac (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90a45905e5b7b69a
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F01AtanShifted.hi) = q11EdgeS003G018082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F01AtanShifted.lo) = q11EdgeS003G018082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082F01AtanValue_exact : atanI q11EdgeS003G018082F01AtanArgument = q11EdgeS003G018082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082F01AtanArgument q11EdgeS003G018082F01AtanMagnitude q11EdgeS003G018082F01AtanPositive q11EdgeS003G018082F01AtanValue
    q11EdgeS003G018082F01AtanMagnitude_exact q11EdgeS003G018082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01AtanArgument = N3.frac (19648053721128139461101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (19648053721128139461101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19648053721128139461101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F01AtanPositive.lo = N3.frac (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_210cccd14e6a4585
  have hBridge10 : q11EdgeS003G018082F01AtanPositive.hi = N3.frac (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90a45905e5b7b69a
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1643249311651 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2602883686533687678804210889389273974859436558518050773654150275853369449931783468040605184885661639694500785295453282848153147996671024174873388980761678447639099604992 rfl
  have hInt13 : (8539797218669703307002285815017799452439998961552087190403638928334619151746532697902785234802283891079534652821554496224703019439817738160370014721364278647607681412817 : Int) * 1099511627776 < ((1643249311651 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3111164859964704501516664680024137631182797481815912420878450623044910980803915523027603106161754064316446429429169399699674826686698253249760149169638321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS003G018082F01AtanPositive.lo) = N3.frac (1643249311651) 1099511627776 := root129_rdn_cert (1643249311651 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1643249311653 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2605813095949477650347648909603043816627738332910291933669622021834067376408229326011354578990975697889565822181752655970004266790052537261576751067100431907781601132543 rfl
  have hInt17 : (8539797218674902868163342388993332693603817401377178213757096899754747378205805487952886687499482363171841790760147366794922878054536206079268356380689199795167860822319 : Int) * 1099511627776 ≤ (1643249311653 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3108235450548914529973226659810367789414495707423671260862978877064213054327469665056853712056440006121381392542870026577823707893316740163056787083299568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS003G018082F01AtanPositive.hi) = N3.frac (1643249311653) 1099511627776 := root129_rup_cert (1643249311653 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082F01AtanValue.lo = N3.frac (1643249311651) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082F01AtanValue.hi = N3.frac (1643249311653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643249311651 : Int) * 1099511627776 = (1643249311651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082F01AtanPositive.lo) = q11EdgeS003G018082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643249311653 : Int) * 1099511627776 = (1643249311653 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082F01AtanPositive.hi) = q11EdgeS003G018082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082F01 : EV := ⟨⟨((497619410265 : Rat) / 274877906944), ((1990477641065 : Rat) / 1099511627776)⟩, ⟨((2978361977281 : Rat) / 2199023255552), ((2978361977283 : Rat) / 2199023255552)⟩, ⟨((1643249311651 : Rat) / 1099511627776), ((1643249311653 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082F01AtU_exact : edge q11EdgeS003G018082F01U q11EdgeS003G018082Y = q11EdgeS003G018082F01 := by
  refine q11Edge082_exact q11EdgeS003G018082F01U q11EdgeS003G018082Y q11EdgeS003G018082F01LogArgument q11EdgeS003G018082F01AtanArgument q11EdgeS003G018082F01LogValue q11EdgeS003G018082F01AtanValue q11EdgeS003G018082F01
    q11EdgeS003G018082F01LogArgument_exact q11EdgeS003G018082F01AtanArgument_exact q11EdgeS003G018082F01LogValue_exact q11EdgeS003G018082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F01U = N3.frac (19648053721128139461101) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (19648053721128139461101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19648053721128139461101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082F01LogValue.lo = N3.frac (2978361977281) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082F01LogValue.hi = N3.frac (2978361977283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2978361977281 : Int) * (2199023255552 : Int) = (2978361977281 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) = N3.frac (2978361977281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2978361977283 : Int) * (2199023255552 : Int) = (2978361977283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) = N3.frac (2978361977283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082F01AtanValue.lo = N3.frac (1643249311651) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082F01AtanValue.hi = N3.frac (1643249311653) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2978361977281 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (779338721729 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) - (1 : Rat)) = N3.frac (779338721729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19648053721128139461101 : Int) * (779338721729 : Int) * (11184184903966938186329085706240000 : Int) = (15312489071486726047426496258963629 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) - (1 : Rat))) = N3.frac (15312489071486726047426496258963629) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1643249311651 : Int) * (8737644456224170458069598208 : Int) = (3855127915055829506179453125 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.lo) = N3.frac (3855127915055829506179453125) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15312489071486726047426496258963629 : Int) * 8737644456224170458069598208 + (3855127915055829506179453125 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (20247052802758187815336196258963629 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.lo)) = N3.frac (20247052802758187815336196258963629) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2978361977283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (779338721731 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) - (1 : Rat)) = N3.frac (779338721731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19648053721128139461101 : Int) * (779338721731 : Int) * (11184184903966938186329085706240000 : Int) = (15312489071526022154868752537885831 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) - (1 : Rat))) = N3.frac (15312489071526022154868752537885831) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1643249311653 : Int) * (8737644456224170458069598208 : Int) = (3855127915060521585327421875 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.hi) = N3.frac (3855127915060521585327421875) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15312489071526022154868752537885831 : Int) * 8737644456224170458069598208 + (3855127915060521585327421875 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (20247052802803489784087852537885831 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.hi)) = N3.frac (20247052802803489784087852537885831) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1990477641060 : Int) * 11184184903966938186329085706240000 ≤ (20247052802758187815336196258963629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304389997077187962142030355759104 rfl
  have hInt80 : (20247052802758187815336196258963629 : Int) * 1099511627776 < ((1990477641060 : Int)+1) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10879794906889750224187055350480895 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.lo))) = N3.frac (1990477641060) 1099511627776 := root129_rdn_cert (1990477641060 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1990477641065 : Int)-1) * 11184184903966938186329085706240000 < (20247052802803489784087852537885831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5377691784800517150627087417081855 rfl
  have hInt84 : (20247052802803489784087852537885831 : Int) * 1099511627776 ≤ (1990477641065 : Int) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5806493119166421035701998289158144 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.hi))) = N3.frac (1990477641065) 1099511627776 := root129_rup_cert (1990477641065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082F01.g.lo = N3.frac (497619410265) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1990477641060 : Int) * 274877906944 = (497619410265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.lo))) = q11EdgeS003G018082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082F01.g.hi = N3.frac (1990477641065) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1990477641065 : Int) * 1099511627776 = (1990477641065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F01AtanValue.hi))) = q11EdgeS003G018082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082F01.l.lo = N3.frac (2978361977281) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2978361977281 : Int) * 2199023255552 = (2978361977281 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.lo) = q11EdgeS003G018082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082F01.l.hi = N3.frac (2978361977283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2978361977283 : Int) * 2199023255552 = (2978361977283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F01LogValue.hi) = q11EdgeS003G018082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082F01.a.lo = N3.frac (1643249311651) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643249311651 : Int) * 1099511627776 = (1643249311651 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082F01AtanValue.lo = q11EdgeS003G018082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082F01.a.hi = N3.frac (1643249311653) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643249311653 : Int) * 1099511627776 = (1643249311653 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082F01AtanValue.hi = q11EdgeS003G018082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082F01_exact : edge (q11EdgeS003G018082X + frequencyEdge 1) q11EdgeS003G018082Y = q11EdgeS003G018082F01 := by
  rw [q11EdgeS003G018082F01U_exact]
  exact q11EdgeS003G018082F01AtU_exact

end Li2Lean.P0.Q11Data
end
